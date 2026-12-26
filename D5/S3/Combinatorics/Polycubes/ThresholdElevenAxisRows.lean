/- GID: D5/S3/Combinatorics/Polycubes/ThresholdElevenAxisRows
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ThresholdElevenAxisRows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.Card]
   utility: none
   digest: Threshold exchanges rule out two gained axes at radius three. -/

import D5.S3.Combinatorics.Polycubes.ThresholdComplementRows

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.ThresholdElevenAxisRows

open Finset
open IntervalThresholdObstruction IntervalRowFiber ThresholdPairCarriers ThresholdComplementRows

private theorem force_minimum_overlap {P W : Finset (Fin 11)}
    (pSize : P.card = 4) (wSize : W.card ≤ 5) (cost : 14 ≤ carrierCost 3 W P) :
    3 ≤ (W ∩ P).card := by
  have count := card_union_add_card_inter W P
  unfold carrierCost at cost
  omega

private theorem sum_replacement_winning {w : Fin 11 → ℕ} {q : ℕ}
    {B : Finset (Fin 11)} {t x : Fin 11}
    (tB : t ∈ B) (xB : x ∉ B) (weights : w t ≤ w x) (win : winning w q B) :
    winning w q (insert x (B.erase t)) := by
  have xErase : x ∉ B.erase t := fun h => xB (mem_of_mem_erase h)
  have split := sum_erase_add B w tB
  unfold winning at win ⊢
  rw [sum_insert xErase]
  omega

private theorem against_inside {B S T : Finset (Fin 11)} {i : Fin 11}
    (inB : i ∈ B) (inT : i ∈ T) (outS : i ∉ S) : ¬ towardComplement B S T :=
  fun h => outS (mem_inter.mp (h.1 (mem_inter.mpr ⟨inT,inB⟩))).1

private theorem against_outside {B S T : Finset (Fin 11)} {i : Fin 11}
    (outB : i ∉ B) (inS : i ∈ S) (outT : i ∉ T) : ¬ towardComplement B S T :=
  fun h => outT (mem_sdiff.mp (h.2 (mem_sdiff.mpr ⟨inS,outB⟩))).1

private theorem eleven_axis_split_shared_axes {n : ℕ} {w : Fin 11 → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin 11))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V → 14 ≤ carrierCost 3 U V)
    {A B C D : Finset (Fin 11)} {z t x a c : Fin 11}
    (core : B ∩ D = {z}) (cover : B ∪ D = univ)
    (bSize : B.card = 5) (dSize : D.card = 7)
    (tB : t ∈ B) (tD : t ∉ D) (xD : x ∈ D) (xB : x ∉ B)
    (aEq : A = {z,t,x,a}) (cEq : C = {z,t,x,c})
    (aSize : A.card = 4) (cSize : C.card = 4) (ac : a ≠ c)
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D) : False := by
  classical
  have zCore : z ∈ B ∩ D := core.symm ▸ mem_singleton_self z
  obtain ⟨zB,zD⟩ := mem_inter.mp zCore
  have zt : z ≠ t := fun e => tD (e ▸ zD)
  have zx : z ≠ x := fun e => xB (e ▸ zB)
  have tx : t ≠ x := fun e => xB (e ▸ tB)
  have privateInSmall {P : Finset (Fin 11)} {u : Fin 11}
      (pEq : P = {z,t,x,u}) (pSize : P.card = 4) (mP : minimalWinner w q P) : u ∈ B := by
    by_contra uB
    have h : B ∩ P ⊆ ({z,t} : Finset (Fin 11)) := by
      intro i hi
      obtain ⟨iB,iP⟩ := mem_inter.mp hi
      rw [pEq] at iP
      simp only [mem_insert,mem_singleton] at iP ⊢
      rcases iP with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (xB iB).elim
      · exact (uB iB).elim
    have lower := force_minimum_overlap pSize (by omega : B.card ≤ 5) (minimum B P mB mP)
    have upper := card_le_card h
    have size := card_insert_le z ({t} : Finset (Fin 11))
    rw [card_singleton] at size
    omega
  have aB := privateInSmall aEq aSize mA
  have cB := privateInSmall cEq cSize mC
  have bNeD : B ≠ D := fun e => tD (e ▸ tB)
  have distinct {P : Finset (Fin 11)} {u : Fin 11}
      (pEq : P = {z,t,x,u}) (pSize : P.card = 4) : u ≠ z ∧ u ≠ t ∧ u ≠ x := by
    have upper : ({z,t,x} : Finset (Fin 11)).card ≤ 3 := by
      have h := card_insert_le z ({t,x} : Finset (Fin 11))
      have v := card_insert_le t ({x} : Finset (Fin 11))
      rw [card_singleton] at v
      omega
    have contradiction_of_eq (e : P = {z,t,x}) : False := by
      rw [e] at pSize
      omega
    exact ⟨fun e => contradiction_of_eq (by rw [pEq,e]; ext i; simp only [mem_insert,mem_singleton]; tauto),
      fun e => contradiction_of_eq (by rw [pEq,e]; ext i; simp only [mem_insert,mem_singleton]; tauto),
      fun e => contradiction_of_eq (by rw [pEq,e]; ext i; simp)⟩
  obtain ⟨az,at',ax⟩ := distinct aEq aSize
  obtain ⟨cz,ct',cx⟩ := distinct cEq cSize
  have aA : a ∈ A := by rw [aEq]; simp
  have cC : c ∈ C := by rw [cEq]; simp
  have aC : a ∉ C := by rw [cEq]; simp [az,at',ax,ac]
  have cA : c ∉ A := by rw [aEq]; simp [cz,ct',cx,ac.symm]
  have kA : B ∩ D ⊆ A := by rw [core,aEq]; simp
  have kC : B ∩ D ⊆ C := by rw [core,cEq]; simp
  have tA : t ∈ A := by rw [aEq]; simp
  have tC : t ∈ C := by rw [cEq]; simp
  have xA : x ∈ A := by rw [aEq]; simp
  have xC : x ∈ C := by rw [cEq]; simp
  have close {W : Finset (Fin 11)} (mW : minimalWinner w q W) (zW : z ∈ W)
      (aw : ¬ towardComplement B A W) (wa : ¬ towardComplement B W A)
      (cw : ¬ towardComplement B C W) (wc : ¬ towardComplement B W C) : False := by
    have nAC := against_inside cB cC cA
    have nCA := against_inside aB aA aC
    apply covering_anchors_avoid_three_incomparable rows complete bound mB mD cover bNeD ![A,C,W]
    · intro i
      fin_cases i <;> first | exact mA | exact mC | exact mW
    · intro i
      fin_cases i <;> first | exact kA | exact kC | simpa [core] using zW
    · intro i j ne
      fin_cases i <;> fin_cases j <;>
        first | exact (ne rfl).elim | exact nAC | exact nCA | exact aw |
          exact wa | exact cw | exact wc
  rcases le_total (w t) (w x) with le | ge
  · obtain ⟨W,sub,mW⟩ := minimal_inside (sum_replacement_winning tB xB le mB.1)
    have nott : t ∉ W := fun ht => by simpa [tx] using sub ht
    have wSize : W.card ≤ 5 := by
      have h := card_le_card sub
      have abs : x ∉ B.erase t := fun e => xB (mem_of_mem_erase e)
      rw [card_insert_of_notMem abs,card_erase_of_mem tB,bSize] at h
      omega
    have retained {P : Finset (Fin 11)} {u : Fin 11}
        (pEq : P = {z,t,x,u}) (pSize : P.card = 4) (mP : minimalWinner w q P) :
        z ∈ W ∧ u ∈ W := by
      have lo := force_minimum_overlap pSize wSize (minimum W P mW mP)
      constructor
      · by_contra notz
        have inside : W ∩ P ⊆ ({x,u} : Finset (Fin 11)) := by
          intro i hi
          obtain ⟨iw,ip⟩ := mem_inter.mp hi
          rw [pEq] at ip
          simp only [mem_insert,mem_singleton] at ip ⊢
          rcases ip with rfl | rfl | rfl | rfl
          · exact (notz iw).elim
          · exact (nott iw).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
        have up := card_le_card inside
        have card := card_insert_le x ({u} : Finset (Fin 11))
        rw [card_singleton] at card
        omega
      · by_contra notu
        have inside : W ∩ P ⊆ ({z,x} : Finset (Fin 11)) := by
          intro i hi
          obtain ⟨iw,ip⟩ := mem_inter.mp hi
          rw [pEq] at ip
          simp only [mem_insert,mem_singleton] at ip ⊢
          rcases ip with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact (nott iw).elim
          · exact Or.inr rfl
          · exact (notu iw).elim
        have up := card_le_card inside
        rw [card_pair zx] at up
        omega
    obtain ⟨zW,aW⟩ := retained aEq aSize mA
    have cW := (retained cEq cSize mC).2
    exact close mW zW (against_inside cB cW cA) (against_inside tB tA nott)
      (against_inside aB aW aC) (against_inside tB tC nott)
  · obtain ⟨W,sub,mW⟩ := minimal_inside (sum_replacement_winning xD tD ge mD.1)
    have notx : x ∉ W := fun hx => by simpa [tx.symm] using sub hx
    have wSize : W.card ≤ 7 := by
      have h := card_le_card sub
      have abs : t ∉ D.erase x := fun e => tD (mem_of_mem_erase e)
      rw [card_insert_of_notMem abs,card_erase_of_mem xD,dSize] at h
      omega
    have noPrivate {i : Fin 11} (ib : i ∈ B) (iz : i ≠ z) (it : i ≠ t) : i ∉ W := by
      intro h
      have d := (mem_insert.mp (sub h)).resolve_left it
      have hz := mem_singleton.mp (core ▸ mem_inter.mpr ⟨ib,mem_of_mem_erase d⟩)
      exact iz hz
    have na := noPrivate aB az at'
    have nc := noPrivate cB cz ct'
    have zW : z ∈ W := by
      by_contra nz
      have subA : W ∩ A ⊆ ({t} : Finset (Fin 11)) := by
        intro i h
        obtain ⟨iw,ia⟩ := mem_inter.mp h
        rw [aEq] at ia
        simp only [mem_insert,mem_singleton] at ia ⊢
        rcases ia with rfl | rfl | rfl | rfl
        · exact (nz iw).elim
        · rfl
        · exact (notx iw).elim
        · exact (na iw).elim
      have hi := card_le_card subA
      rw [card_singleton] at hi
      have cost := minimum W A mW mA
      have count := card_union_add_card_inter W A
      unfold carrierCost at cost
      omega
    exact close mW zW (against_outside xB xA notx) (against_inside aB aA na)
      (against_outside xB xC notx) (against_inside cB cC nc)

private abbrev wt (w : Fin 11 → ℕ) (S : Finset (Fin 11)) := ∑ i ∈ S, w i

private theorem no_three_at_eleven {w : Fin 11 → ℕ} {q : ℕ} {A S : Finset (Fin 11)}
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V → 14 ≤ carrierCost 3 U V)
    (mA : minimalWinner w q A) (aSize : A.card = 4) (small : S.card ≤ 3) :
    ¬ winning w q S := by
  intro win
  obtain ⟨T,sub,mT⟩ := minimal_inside win
  have tiny := (card_le_card sub).trans small
  have across : (T ∩ A).card ≤ 2 := by
    by_contra! large
    have eq : T ∩ A = T := eq_of_subset_of_card_le inter_subset_left (by omega)
    have same := minimal_same_of_subset mA (eq ▸ inter_subset_right) mT.1
    rw [same,aSize] at tiny
    omega
  have count := card_union_add_card_inter T A
  have lower := minimum T A mT mA
  unfold carrierCost at lower
  omega

private theorem eleven_axis_shared_axes_in_one_anchor {n : ℕ} {w : Fin 11 → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin 11))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V → 14 ≤ carrierCost 3 U V)
    {A B C D : Finset (Fin 11)} {z t x a c : Fin 11}
    (core : B ∩ D = {z}) (cover : B ∪ D = univ)
    (dLarge : 4 ≤ D.card)
    (tB : t ∈ B) (tD : t ∉ D) (xB : x ∈ B) (xD : x ∉ D)
    (aB : a ∉ B) (cB : c ∉ B)
    (aEq : A = {z,t,x,a}) (cEq : C = {z,t,x,c})
    (aSize : A.card = 4) (ac : a ≠ c)
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D) : False := by
  classical
  have zCore : z ∈ B ∩ D := core.symm ▸ mem_singleton_self z
  obtain ⟨zB,zD⟩ := mem_inter.mp zCore
  have zt : z ≠ t := fun e => tD (e ▸ zD)
  have zx : z ≠ x := fun e => xD (e ▸ zD)
  have az : a ≠ z := fun e => aB (e.symm ▸ zB)
  have at' : a ≠ t := fun e => aB (e.symm ▸ tB)
  have ax : a ≠ x := fun e => aB (e.symm ▸ xB)
  have cz : c ≠ z := fun e => cB (e.symm ▸ zB)
  have ct' : c ≠ t := fun e => cB (e.symm ▸ tB)
  have cx : c ≠ x := fun e => cB (e.symm ▸ xB)
  have tx : t ≠ x := by
    intro e
    have equal : A = {z,t,a} := by rw [aEq,← e]; simp
    rw [equal] at aSize
    have le := card_insert_le z ({t,a} : Finset (Fin 11))
    have le' := card_insert_le t ({a} : Finset (Fin 11))
    rw [card_singleton] at le'
    omega
  have bNeD : B ≠ D := fun e => tD (e ▸ tB)
  have aA : a ∈ A := by rw [aEq]; simp
  have cC : c ∈ C := by rw [cEq]; simp
  have aC : a ∉ C := by rw [cEq]; simp [az,at',ax,ac]
  have cA : c ∉ A := by rw [aEq]; simp [cz,ct',cx,ac.symm]
  have tA : t ∈ A := by rw [aEq]; simp
  have tC : t ∈ C := by rw [cEq]; simp
  have coreA : B ∩ D ⊆ A := by rw [core,aEq]; simp
  have coreC : B ∩ D ⊆ C := by rw [core,cEq]; simp
  have close {W : Finset (Fin 11)} (mW : minimalWinner w q W) (zW : z ∈ W)
      (aw : ¬ towardComplement B A W) (wa : ¬ towardComplement B W A)
      (cw : ¬ towardComplement B C W) (wc : ¬ towardComplement B W C) : False := by
    have nAC := against_outside aB aA aC
    have nCA := against_outside cB cC cA
    apply covering_anchors_avoid_three_incomparable rows complete bound mB mD cover bNeD ![A,C,W]
    · intro i
      fin_cases i <;> first | exact mA | exact mC | exact mW
    · intro i
      fin_cases i <;> first | exact coreA | exact coreC | simpa [core] using zW
    · intro i j ne
      fin_cases i <;> fin_cases j <;>
        first | exact (ne rfl).elim | exact nAC | exact nCA | exact aw |
          exact wa | exact cw | exact wc
  obtain ⟨d,dD,dFresh⟩ : ∃ d ∈ D, d ∉ ({z,a,c} : Finset (Fin 11)) := by
    by_contra! bad
    have h := card_le_card bad
    have up := card_insert_le z ({a,c} : Finset (Fin 11))
    rw [card_pair ac] at up
    omega
  have dz : d ≠ z := fun e => dFresh (by simp [e])
  have da : d ≠ a := fun e => dFresh (by simp [e])
  have dc : d ≠ c := fun e => dFresh (by simp [e])
  have dB : d ∉ B := fun h => dz (mem_singleton.mp (core ▸ mem_inter.mpr ⟨h,dD⟩))
  have dt : d ≠ t := fun e => dB (e.symm ▸ tB)
  have dx : d ≠ x := fun e => dB (e.symm ▸ xB)
  let S : Finset (Fin 11) := {z,t,x,d}
  by_cases win : winning w q S
  · have sizeS : S.card = 4 := by
      dsimp only [S]
      rw [card_insert_of_notMem (by simp [zt,zx,dz.symm]),
        card_insert_of_notMem (by simp [tx,dt.symm]),card_pair dx.symm]
    have mS : minimalWinner w q S :=
      ⟨win, fun P proper => no_three_at_eleven minimum mA aSize (by have h := card_lt_card proper; omega)⟩
    exact close mS (by simp [S])
      (against_outside aB aA (by simp [S,az,at',ax,da.symm]))
      (against_outside dB (by simp [S]) (by rw [aEq]; simp [dz,dt,dx,da]))
      (against_outside cB cC (by simp [S,cz,ct',cx,dc.symm]))
      (against_outside dB (by simp [S]) (by rw [cEq]; simp [dz,dt,dx,dc]))
  · let R := ((B.erase z).erase t).erase x
    let T := D.erase d
    have disj : Disjoint T R := by
      apply disjoint_left.mpr
      intro i hi hj
      have bits := (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hj)))
      have both := mem_inter.mpr ⟨bits.2,mem_of_mem_erase hi⟩
      exact bits.1 (mem_singleton.mp (core ▸ both))
    have splitB : wt w R + w x + w t + w z = wt w B := by
      unfold R wt
      rw [sum_erase_add _ _ (by simp [mem_erase,zx.symm,tx.symm,xB]),
        sum_erase_add _ _ (by simp [mem_erase,zt.symm,tB]),sum_erase_add _ _ zB]
    have splitD : wt w T + w d = wt w D := sum_erase_add _ _ dD
    have lose : wt w S < q := Nat.lt_of_not_ge win
    have four : wt w S = w z + w t + w x + w d := by
      unfold S wt
      rw [sum_insert (by simp [zt,zx,dz.symm]),sum_insert (by simp [tx,dt.symm]),
        sum_insert (by simp [dx.symm]),sum_singleton]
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
    have dA : d ∉ A := by rw [aEq]; simp [dz,dt,dx,da]
    have zW : z ∈ W := by
      by_contra nz
      have outside : W ∪ A ⊂ univ := Finset.ssubset_iff_subset_ne.mpr
        ⟨subset_univ _, fun e => (notMem_union.mpr ⟨noD,dA⟩) (e.symm ▸ mem_univ d)⟩
      have join := card_lt_card outside
      rw [card_univ,Fintype.card_fin] at join
      have meet : W ∩ A ⊆ ({a} : Finset (Fin 11)) := by
        intro i h
        obtain ⟨iw,ia⟩ := mem_inter.mp h
        rw [aEq] at ia
        simp only [mem_insert,mem_singleton] at ia ⊢
        rcases ia with rfl | rfl | rfl | rfl
        · exact (nz iw).elim
        · exact (noT iw).elim
        · exact (noX iw).elim
        · rfl
      have up := card_le_card meet
      rw [card_singleton] at up
      have h := minimum W A mW mA
      unfold carrierCost at h
      omega
    obtain ⟨u,uW,uR⟩ : ∃ u ∈ W, u ∈ R := by
      by_contra! none
      have inT : W ⊆ T := fun i hi => (mem_union.mp (sub hi)).resolve_right (none i hi)
      exact mD.2 W (inT.trans_ssubset (erase_ssubset dD)) mW.1
    have bits : u ≠ x ∧ u ≠ t ∧ u ≠ z ∧ u ∈ B := by
      simpa [R,mem_erase,and_assoc] using uR
    obtain ⟨ux,ut,uz,uB⟩ := bits
    have ua : u ≠ a := fun e => aB (e ▸ uB)
    have uc : u ≠ c := fun e => cB (e ▸ uB)
    exact close mW zW (against_inside uB uW (by rw [aEq]; simp [uz,ut,ux,ua]))
      (against_inside tB tA noT) (against_inside uB uW (by rw [cEq]; simp [uz,ut,ux,uc]))
      (against_inside tB tC noT)


/-- At radius three and eleven axes, covering anchors exclude a tied pair gaining two axes in its intersection. -/
theorem eleven_axis_two_gained_axes_excluded {n : ℕ} {w : Fin 11 → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin 11))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (minimum : ∀ U V, minimalWinner w q U → minimalWinner w q V → 14 ≤ carrierCost 3 U V)
    {A B C D : Finset (Fin 11)} {z t x : Fin 11}
    (core : B ∩ D = {z}) (cover : B ∪ D = univ)
    (meet : A ∩ C = {z,t,x}) (zt : z ≠ t) (zx : z ≠ x) (tx : t ≠ x)
    (aSize : A.card = 4) (cSize : C.card = 4)
    (bOdd : B.card % 2 = 1) (dOdd : D.card % 2 = 1)
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D) : False := by
  classical
  have decompose {S : Finset (Fin 11)} (h : ({z,t,x} : Finset (Fin 11)) ⊆ S)
      (size : S.card = 4) :
      ∃ a, a ∈ S \ ({z,t,x} : Finset (Fin 11)) ∧ S = {z,t,x,a} := by
    have kExact : ({z,t,x} : Finset (Fin 11)).card = 3 := by
      rw [card_insert_of_notMem (by simp [zt,zx]),card_pair tx]
    have counts := card_sdiff_add_card_eq_card h
    rw [kExact] at counts
    have remainder : (S \ ({z,t,x} : Finset (Fin 11))).card = 1 := by omega
    obtain ⟨a,ha⟩ := card_eq_one.mp remainder
    have result := sdiff_union_of_subset h
    rw [ha,singleton_union] at result
    exact ⟨a,ha.symm ▸ mem_singleton_self _,by
      rw [← result]; ext i; simp only [mem_insert,mem_singleton]; tauto⟩
  obtain ⟨a,ha,aEq⟩ := decompose (meet ▸ inter_subset_left) aSize
  obtain ⟨c,hc,cEq⟩ := decompose (meet ▸ inter_subset_right) cSize
  have ac : a ≠ c := by
    intro e
    have h : a ∈ A ∩ C := mem_inter.mpr ⟨(mem_sdiff.mp ha).1,e.symm ▸ (mem_sdiff.mp hc).1⟩
    exact (mem_sdiff.mp ha).2 (meet ▸ h)
  have orderCount : B.card + D.card = 12 := by
    have h := card_union_add_card_inter B D
    simpa [cover,core] using h.symm
  have blarge : 4 ≤ B.card := by
    by_contra! small
    exact no_three_at_eleven minimum mA aSize (by omega) mB.1
  have dlarge : 4 ≤ D.card := by
    by_contra! small
    exact no_three_at_eleven minimum mA aSize (by omega) mD.1
  have orientation {B D : Finset (Fin 11)} (core : B ∩ D = {z}) (cover : B ∪ D = univ)
      (bSize : B.card = 5) (dSize : D.card = 7)
      (bOdd : B.card % 2 = 1) (dOdd : D.card % 2 = 1)
      (mB : minimalWinner w q B) (mD : minimalWinner w q D) : False := by
    have side (i : Fin 11) (iz : z ≠ i) : (i ∈ B ∧ i ∉ D) ∨ (i ∈ D ∧ i ∉ B) := by
      rcases mem_union.mp (cover.symm ▸ mem_univ i) with iB | iD
      · exact Or.inl ⟨iB,fun iD => iz (mem_singleton.mp (core ▸ mem_inter.mpr ⟨iB,iD⟩)).symm⟩
      · exact Or.inr ⟨iD,fun iB => iz (mem_singleton.mp (core ▸ mem_inter.mpr ⟨iB,iD⟩)).symm⟩
    have both {B D : Finset (Fin 11)} (core : B ∩ D = {z}) (cover : B ∪ D = univ)
        (dLarge : 4 ≤ D.card) (bOdd : B.card % 2 = 1)
        (mB : minimalWinner w q B) (mD : minimalWinner w q D)
        (tB : t ∈ B) (tD : t ∉ D) (xB : x ∈ B) (xD : x ∉ D) : False := by
      have zB := (mem_inter.mp (core.symm ▸ mem_singleton_self z)).1
      have outside {P : Finset (Fin 11)} {i : Fin 11} (pEq : P = {z,t,x,i})
          (pSize : P.card = 4) (mP : minimalWinner w q P) : i ∉ B := by
        intro ib
        have sub : P ⊆ B := by rw [pEq]; simp [insert_subset_iff,zB,tB,xB,ib]
        have eq := minimal_same_of_subset mB sub mP.1
        rw [← eq,pSize] at bOdd
        omega
      exact eleven_axis_shared_axes_in_one_anchor rows complete bound minimum core cover dLarge
        tB tD xB xD (outside aEq aSize mA) (outside cEq cSize mC)
        aEq cEq aSize ac mA mB mC mD
    rcases side t zt with ⟨tB,tD⟩ | ⟨tD,tB⟩ <;> rcases side x zx with ⟨xB,xD⟩ | ⟨xD,xB⟩
    · exact both core cover (by omega) bOdd mB mD tB tD xB xD
    · exact eleven_axis_split_shared_axes rows complete bound minimum core cover bSize dSize
        tB tD xD xB aEq cEq aSize cSize ac mA mB mC mD
    · have swap {i : Fin 11} :
          ({z,t,x,i} : Finset (Fin 11)) = {z,x,t,i} := by
        rw [show ({t,x,i} : Finset (Fin 11)) = {x,t,i} from insert_comm t x {i}]
      exact eleven_axis_split_shared_axes rows complete bound minimum core cover bSize dSize
        xB xD tD tB (aEq.trans swap) (cEq.trans swap) aSize cSize ac mA mB mC mD
    · exact both (by rwa [inter_comm]) (by rwa [union_comm]) (by omega) dOdd mD mB tD tB xD xB
  by_cases bFive : B.card = 5
  · exact orientation core cover bFive (by omega) bOdd dOdd mB mD
  · exact orientation (by rwa [inter_comm]) (by rwa [union_comm]) (by omega) (by omega) dOdd bOdd mD mB

end D5.S3.Combinatorics.Polycubes.ThresholdElevenAxisRows
