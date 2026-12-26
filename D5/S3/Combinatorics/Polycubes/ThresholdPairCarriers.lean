/- GID: D5/S3/Combinatorics/Polycubes/ThresholdPairCarriers
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ThresholdPairCarriers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.Card]
   utility: none
   digest: The two-change restriction and threshold weights constrain equal and nested optimal pair carriers. -/

import D5.S3.Combinatorics.Polycubes.IntervalThresholdObstruction
import Mathlib.Data.Finset.Card

/-! The two-change restriction and threshold weights constrain equal and nested optimal pair carriers. -/

set_option autoImplicit false

open Finset
open D5.S3.Combinatorics.Polycubes.IntervalRowFiber
open D5.S3.Combinatorics.Polycubes.IntervalThresholdObstruction

namespace D5.S3.Combinatorics.Polycubes.ThresholdPairCarriers

private def alternatingCorner (row : Fin 5) (col : Fin 4) : Bool :=
  if row = 4 then col = 0 || col = 2
  else row.val = col.val || row.val = (col.val + 1) % 4

private theorem no_alternating_corner_order :
    ¬ ∃ order : Equiv.Perm (Fin 5), ∀ col,
      (changes (fun row => alternatingCorner (order row)) col).card ≤ 2 := by
  decide +kernel

private theorem avoids_alternating_corner {n : ℕ} {C : Type*} (member : Fin (n + 1) → C → Bool)
    (p : Fin 5 ↪ Fin (n + 1)) (col : Fin 4 → C)
    (bound : ∀ j, (changes member (col j)).card ≤ 2)
    (bits : ∀ i j, member (p i) (col j) = alternatingCorner i j) : False := by
  classical
  let selected := Finset.univ.map p
  have hcard : selected.card = 5 := by simp [selected]
  let order := selected.orderEmbOfFin hcard
  let select := Finset.equivMap p (Finset.univ : Finset (Fin 5))
  let fromAll : Fin 5 ≃ ↥(Finset.univ : Finset (Fin 5)) :=
    ⟨fun i => ⟨i, mem_univ i⟩, Subtype.val, fun _ => rfl, fun _ => Subtype.ext rfl⟩
  let perm : Equiv.Perm (Fin 5) := (selected.orderIsoOfFin hcard).toEquiv.trans
    ((fromAll.trans select).symm)
  have same (i : Fin 5) : p (perm i) = order i := by
    have eq : (fromAll.trans select) (perm i) = selected.orderIsoOfFin hcard i := by simp [perm]
    exact congrArg Subtype.val eq
  apply no_alternating_corner_order
  refine ⟨perm, fun j => ?_⟩
  have restriction := restrict_changes (fun i => member i (col j)) order
  have row_match (i : Fin 5) : alternatingCorner (perm i) j = member (order i) (col j) := by
    rw [← same i, bits]
  simpa only [changes, row_match] using restriction.trans (bound j)



private def blockRow {k : ℕ} (K : Finset (Fin k)) (E : Fin 4 → Finset (Fin k))
    (i : Fin 4) : Finset (Fin k) :=
  K ∪ E i ∪ E (i - 1)

private theorem alternatingCorner_inj : Function.Injective alternatingCorner := by
  decide +kernel

private theorem mem_only_block {k : ℕ} {E : Fin 4 → Finset (Fin k)}
    (apart : ∀ i j, i ≠ j → Disjoint (E i) (E j)) {x : Fin k} {i : Fin 4}
    (hx : x ∈ E i) (j : Fin 4) : x ∈ E j ↔ i = j := by
  constructor
  · intro hj
    by_contra ne
    exact Finset.disjoint_left.mp (apart i j ne) hx hj
  · rintro rfl
    exact hx

private theorem opposite_blocks_lose {k n : ℕ} (w : Fin k → ℕ) (q : ℕ)
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (K : Finset (Fin k)) (E : Fin 4 → Finset (Fin k))
    (apart : ∀ i j, i ≠ j → Disjoint (E i) (E j))
    (outside : ∀ i, Disjoint K (E i))
    (inhabited : ∀ i, (E i).Nonempty)
    (minimal : ∀ i, minimalWinner w q (blockRow K E i)) :
    ¬ winning w q (K ∪ E 0 ∪ E 2) := by
  classical
  intro win
  obtain ⟨S, sub, smin⟩ := minimal_inside win
  have notK {x : Fin k} {i : Fin 4} (hi : x ∈ E i) : x ∉ K :=
    fun hk => Finset.disjoint_left.mp (outside i) hk hi
  have unnecessary (i : Fin 4) (hi : i = 1 ∨ i = 3) {x : Fin k} (hx : x ∈ E i) : x ∉ S := by
    intro hs
    rcases mem_union.mp (sub hs) with h | h
    · rcases mem_union.mp h with hk | h0
      · exact notK hx hk
      · have eq := (mem_only_block apart hx 0).mp h0
        rcases hi with rfl | rfl <;> exact (by decide : _ ≠ _) eq
    · have eq := (mem_only_block apart hx 2).mp h
      rcases hi with rfl | rfl <;> exact (by decide : _ ≠ _) eq
  obtain ⟨y, hy⟩ := inhabited 1
  obtain ⟨z, hz⟩ := inhabited 3
  have hyS : y ∉ S := unnecessary 1 (Or.inl rfl) hy
  have hzS : z ∉ S := unnecessary 3 (Or.inr rfl) hz
  have hit₀ : ∃ x ∈ S, x ∈ E 0 := by
    by_contra! miss
    have subRow : S ⊆ blockRow K E 2 := by
      intro x hx
      rcases mem_union.mp (sub hx) with h | h
      · rcases mem_union.mp h with hk | h0
        · exact mem_union_left _ (mem_union_left _ hk)
        · exact (miss x hx h0).elim
      · exact mem_union_left _ (mem_union_right _ h)
    have proper : S ⊂ blockRow K E 2 := Finset.ssubset_iff_subset_ne.mpr ⟨subRow, fun eq => by
      apply hyS
      rw [eq]
      exact mem_union_right _ hy⟩
    exact (minimal 2).2 S proper smin.1
  have hit₂ : ∃ x ∈ S, x ∈ E 2 := by
    by_contra! miss
    have subRow : S ⊆ blockRow K E 0 := by
      intro x hx
      rcases mem_union.mp (sub hx) with h | h
      · exact mem_union_left _ h
      · exact (miss x hx h).elim
    have proper : S ⊂ blockRow K E 0 := Finset.ssubset_iff_subset_ne.mpr ⟨subRow, fun eq => by
      apply hzS
      rw [eq]
      exact mem_union_right _ hz⟩
    exact (minimal 0).2 S proper smin.1
  obtain ⟨a, haS, ha⟩ := hit₀
  obtain ⟨b, hbS, hb⟩ := hit₂
  let col : Fin 4 → Fin k := ![a, y, b, z]
  have colBlock (j : Fin 4) : col j ∈ E j := by
    fin_cases j
    · exact ha
    · exact hy
    · exact hb
    · exact hz
  let rows₀ : Fin 5 → Finset (Fin k) := Fin.lastCases S (blockRow K E)
  have rowBit (i : Fin 5) (j : Fin 4) :
      decide (col j ∈ rows₀ i) = alternatingCorner i j := by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · have idx : (i.castSucc : Fin 5) ≠ 4 := by
        exact Fin.ne_of_val_ne (by simpa using i.isLt.ne)
      simp only [rows₀, Fin.lastCases_castSucc, blockRow, mem_union, notK (colBlock j),
        false_or, mem_only_block apart (colBlock j), alternatingCorner, idx, ite_false,
        Fin.val_castSucc]
      fin_cases i <;> fin_cases j <;> decide
    · rw [show rows₀ (Fin.last 4) = S by exact Fin.lastCases_last]
      fin_cases j
      · simp [col, alternatingCorner, haS]
      · simp [col, alternatingCorner, hyS]
      · simp [col, alternatingCorner, hbS]
      · simp [col, alternatingCorner, hzS]
  have chosen (i : Fin 5) : ∃ j, rows j = rows₀ i := by
    apply (complete _).mp
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · simpa [rows₀] using minimal i
    · rw [show rows₀ (Fin.last 4) = S by exact Fin.lastCases_last]
      exact smin
  choose idx eq using chosen
  have distinct : Function.Injective idx := by
    intro i j same
    apply alternatingCorner_inj
    funext c
    rw [← rowBit i c, ← rowBit j c, ← eq i, ← eq j, same]
  exact avoids_alternating_corner _ ⟨idx, distinct⟩ col (fun j => bound (col j)) (fun i j => by
    change decide (col j ∈ rows (idx i)) = alternatingCorner i j
    rw [eq, rowBit])


private theorem adjacent_block_cycle_impossible {k n : ℕ} (w : Fin k → ℕ) (q : ℕ)
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (K : Finset (Fin k)) (E : Fin 4 → Finset (Fin k))
    (apart : ∀ i j, i ≠ j → Disjoint (E i) (E j))
    (outside : ∀ i, Disjoint K (E i))
    (inhabited : ∀ i, (E i).Nonempty)
    (minimal : ∀ i, minimalWinner w q (blockRow K E i)) : False := by
  classical
  have low₀ := opposite_blocks_lose w q rows complete bound K E apart outside inhabited minimal
  let rotated : Fin 4 → Finset (Fin k) := fun i => E (i + 1)
  have rotMin (i : Fin 4) : minimalWinner w q (blockRow K rotated i) := by
    have index : i - 1 + 1 = i := by fin_cases i <;> decide
    have prev : i + 1 - 1 = i := by fin_cases i <;> decide
    simpa [blockRow, rotated, index, prev] using minimal (i + 1)
  have low₁ : ¬ winning w q (K ∪ E 1 ∪ E 3) := by
    apply opposite_blocks_lose w q rows complete bound K rotated
      (fun i j neq => apart (i + 1) (j + 1) (fun eq => neq (add_right_cancel eq)))
      (fun i => outside (i + 1)) (fun i => inhabited (i + 1)) rotMin
  let total (F : Finset (Fin k)) : ℕ := ∑ i ∈ F, w i
  have unionTotal (i j : Fin 4) (neq : i ≠ j) :
      total (K ∪ E i ∪ E j) = total K + total (E i) + total (E j) := by
    unfold total
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨outside j, apart i j neq⟩),
      Finset.sum_union (outside i)]
  have h₀ : total (K ∪ E 0 ∪ E 2) < q := Nat.lt_of_not_ge low₀
  have h₁ : total (K ∪ E 1 ∪ E 3) < q := Nat.lt_of_not_ge low₁
  have w₀ : q ≤ total (K ∪ E 0 ∪ E 3) := (minimal 0).1
  have w₂ : q ≤ total (K ∪ E 2 ∪ E 1) := (minimal 2).1
  rw [unionTotal 0 2 (by decide)] at h₀
  rw [unionTotal 1 3 (by decide)] at h₁
  rw [unionTotal 0 3 (by decide)] at w₀
  rw [unionTotal 2 1 (by decide)] at w₂
  omega


/-- Four distinct minimal winners with equal union and intersection across two opposite pairs obstruct a two-change order. -/
theorem equal_pair_carriers_impossible {k n : ℕ} (w : Fin k → ℕ) (q : ℕ)
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (P : Fin 4 → Finset (Fin k)) (injective : Function.Injective P)
    (minimal : ∀ i, minimalWinner w q (P i))
    (union : P 0 ∪ P 2 = P 1 ∪ P 3)
    (inter : P 0 ∩ P 2 = P 1 ∩ P 3) : False := by
  classical
  let K := P 0 ∩ P 2
  let E (i : Fin 4) := (P i ∩ P (i + 1)) \ K
  have restrictions (x : Fin k) :
      ((x ∈ P 0 ∨ x ∈ P 2) ↔ (x ∈ P 1 ∨ x ∈ P 3)) ∧
      ((x ∈ P 0 ∧ x ∈ P 2) ↔ (x ∈ P 1 ∧ x ∈ P 3)) := by
    constructor
    · simpa only [Finset.mem_union] using SetLike.ext_iff.mp union x
    · simpa only [Finset.mem_inter] using SetLike.ext_iff.mp inter x
  have apart (i j : Fin 4) (hne : i ≠ j) : Disjoint (E i) (E j) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨hu, hi⟩ := restrictions x
    fin_cases i <;> fin_cases j <;>
      (try contradiction) <;>
      simp [E, K, Finset.mem_inter, Finset.mem_sdiff] at hx hy <;>
      grind
  have outside (i : Fin 4) : Disjoint K (E i) := by
    exact Finset.disjoint_left.mpr fun x hx h => (mem_sdiff.mp h).2 hx
  have eqRow (i : Fin 4) : blockRow K E i = P i := by
    ext x
    obtain ⟨hu, hi⟩ := restrictions x
    fin_cases i <;> simp [blockRow, E, K] <;> grind
  have nonempty (i : Fin 4) : (E i).Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro eq
    have sub : P i ⊆ P (i - 1) := by
      intro x hx
      rw [← eqRow i] at hx
      simp only [blockRow, eq, union_empty, mem_union] at hx
      rw [← eqRow]
      exact mem_union_left _ (mem_union.mpr hx)
    have unequal : P i ≠ P (i - 1) := fun h => (show i ≠ i - 1 by fin_cases i <;> decide) (injective h)
    exact (minimal (i - 1)).2 (P i) (Finset.ssubset_iff_subset_ne.mpr ⟨sub, unequal⟩) (minimal i).1
  exact adjacent_block_cycle_impossible w q rows complete bound K E apart outside nonempty (fun i => by
    rw [eqRow]; exact minimal i)

private theorem winning_insert_of_weight_le {k : ℕ} (w : Fin k → ℕ) (q : ℕ)
    (S : Finset (Fin k)) {a b : Fin k} (ha : a ∉ S) (hb : b ∉ S) (hle : w a ≤ w b)
    (win : winning w q (insert a S)) : winning w q (insert b S) := by
  unfold winning at win ⊢
  rw [sum_insert ha] at win
  rw [sum_insert hb]
  omega

private theorem winning_upward {k : ℕ} (w : Fin k → ℕ) (q : ℕ)
    {S T : Finset (Fin k)} (sub : S ⊆ T) (win : winning w q S) : winning w q T :=
  win.trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))

private theorem threshold_cross_exchange_obstructed {k n : ℕ} (w : Fin k → ℕ) (q : ℕ)
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (X B : Finset (Fin k)) (x y u v : Fin k)
    (xy : x ≠ y) (xu : x ≠ u) (yu : y ≠ u)
    (xX : x ∉ X) (yX : y ∉ X) (uX : u ∉ X) (vX : v ∉ X)
    (xB : x ∈ B) (yB : y ∈ B) (uB : u ∈ B) (vB : v ∉ B)
    (lose : ¬ winning w q X)
    (wx : winning w q (insert x X)) (wy : winning w q (insert y X))
    (wv : winning w q (insert v X))
    (vx : w v ≤ w x) (vy : w v ≤ w y)
    (minimal : minimalWinner w q B) : False := by
  classical
  have obstruct {z : Fin k} (xz : x ≠ z) (yz : y ≠ z) (zX : z ∉ X)
      (wz : winning w q (insert z X)) {M : Finset (Fin k)}
      (mx : x ∈ M) (my : y ∈ M) (mz : z ∈ M)
      (minM : minimalWinner w q M) : False := by
    let axis : Fin 3 ↪ Fin k := ⟨![x, y, z], by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all⟩
    have outside (i : Fin 3) : axis i ∉ X := by
      fin_cases i <;> first | exact xX | exact yX | exact zX
    have inside (i : Fin 3) : axis i ∈ M := by
      fin_cases i <;> first | exact mx | exact my | exact mz
    have extend (i : Fin 3) : winning w q (insert (axis i) X) := by
      fin_cases i <;> first | exact wx | exact wy | exact wz
    obtain ⟨j, tooMany⟩ := threshold_three_extensions_obstruct_two_changes w q rows complete
      X M axis outside inside lose extend minM
    exact (bound (axis j)).not_gt tooMany
  rcases le_total (w v) (w u) with vu | uv
  · exact obstruct xu yu uX (winning_insert_of_weight_le w q X vX uX vu wv)
      xB yB uB minimal
  let smaller := B.erase u
  have smallerLose : ¬ winning w q smaller := minimal.2 smaller (erase_ssubset uB)
  have vSmall : v ∉ smaller := fun h => vB (mem_of_mem_erase h)
  have uSmall : u ∉ smaller := fun h => (mem_erase.mp h).1 rfl
  have winSwap : winning w q (insert v smaller) := by
    apply winning_insert_of_weight_le w q smaller uSmall vSmall uv
    simpa only [smaller, insert_erase uB] using minimal.1
  obtain ⟨M, sub, minM⟩ := minimal_inside winSwap
  have mv : v ∈ M := by
    by_contra hv
    exact smallerLose (winning_upward w q (fun a ha =>
      (mem_insert.mp (sub ha)).resolve_left (fun eq => hv (eq ▸ ha))) minM.1)
  have keep {a : Fin k} (aB : a ∈ B) (au : a ≠ u) (va : w v ≤ w a) :
      a ∈ M := by
    by_contra ha
    have aSmall : a ∈ smaller := mem_erase.mpr ⟨au, aB⟩
    have rest : M.erase v ⊆ smaller := fun i hi =>
      (mem_insert.mp (sub (mem_of_mem_erase hi))).resolve_left (ne_of_mem_erase hi)
    have mvWin : winning w q (insert v (M.erase v)) := by
      rw [insert_erase mv]
      exact minM.1
    have swapWin := winning_insert_of_weight_le w q (M.erase v) (fun h => (mem_erase.mp h).1 rfl)
      (fun h => ha (mem_of_mem_erase h)) va mvWin
    exact smallerLose (winning_upward w q
      (fun i hi => (mem_insert.mp hi).elim (fun eq => eq.symm ▸ aSmall) (fun h => rest h)) swapWin)
  have xv : x ≠ v := fun eq => vB (eq ▸ xB)
  have yv : y ≠ v := fun eq => vB (eq ▸ yB)
  exact obstruct xv yv vX wv (keep xB xu vx) (keep yB yu vy) mv minM


/-- The cost of a row pair is its union size plus the radius times its intersection size. -/
def carrierCost {k : ℕ} (r : ℕ) (A C : Finset (Fin k)) : ℕ :=
  (A ∪ C).card + r * (A ∩ C).card

private theorem carrierCost_strict_left {k r : ℕ} (positive : 0 < r)
    {A A' C : Finset (Fin k)} (proper : A' ⊂ A) : carrierCost r A' C < carrierCost r A C := by
  have union_le := card_le_card (union_subset_union proper.subset (Subset.rfl : C ⊆ C))
  have inter_le := card_le_card (inter_subset_inter proper.subset (Subset.rfl : C ⊆ C))
  have total := card_union_add_card_inter A C
  have total' := card_union_add_card_inter A' C
  have cardlt := card_lt_card proper
  rcases lt_or_eq_of_le inter_le with lt | eq
  · have grow := Nat.mul_lt_mul_of_pos_left lt positive
    unfold carrierCost
    omega
  · rw [eq] at total'
    unfold carrierCost
    rw [eq]
    omega

private theorem minimum_winner_replacement {k r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    {A C : Finset (Fin k)} (positive : 0 < r) (wA : winning w q A)
    (mC : minimalWinner w q C) {target : ℕ} (attained : carrierCost r A C = target)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T → target ≤ carrierCost r S T) :
    minimalWinner w q A := by
  refine ⟨wA, fun S proper win => ?_⟩
  obtain ⟨T, sub, mT⟩ := minimal_inside win
  have strict := carrierCost_strict_left positive (C := C) (Finset.ssubset_of_subset_of_ssubset sub proper)
  exact (minimum T C mT mC).not_gt (attained ▸ strict)

private theorem count_replace {k : ℕ} {S : Finset (Fin k)} {a b : Fin k}
    (aS : a ∈ S) (bS : b ∉ S) : (insert b (S.erase a)).card = S.card := by
  rw [card_insert_of_notMem (fun h => bS (mem_of_mem_erase h)), card_erase_add_one aS]

private theorem shared_gain {k : ℕ} {S T : Finset (Fin k)} {a b : Fin k}
    (bS : b ∉ S) (aT : a ∉ T) (bT : b ∈ T) :
    (S ∩ T).card + 1 = (insert b (S.erase a) ∩ T).card := by
  have eq : insert b (S.erase a) ∩ T = insert b (S ∩ T) := by
    ext i
    by_cases ib : i = b
    · subst i
      simp [bT]
    · simp only [mem_inter, mem_insert, mem_erase, ib, false_or]
      by_cases ia : i = a
      · subst i
        simp [aT]
      · simp [ia]
  rw [eq, card_insert_of_notMem (fun h => bS (mem_inter.mp h).1)]

private theorem singleton_exchange {k : ℕ} {A C : Finset (Fin k)} {a b : Fin k}
    (aC : a ∉ C) (bU : b ∉ A ∪ C) :
    let A' := insert b (A.erase a)
    A' ∪ C = insert b ((A ∪ C).erase a) ∧ A' ∩ C = A ∩ C := by
  dsimp
  have bC : b ∉ C := fun h => bU (mem_union_right _ h)
  constructor
  · ext i
    by_cases ia : i = a
    · subst i
      simp [aC]
    · simp [ia]
  · ext i
    by_cases ib : i = b
    · subst i
      simp [bC]
    · by_cases ia : i = a
      · subst i
        simp [aC]
      · simp [ib, ia]

private theorem duplicated_exchange {k : ℕ} {A C : Finset (Fin k)} {a b : Fin k}
    (aC : a ∈ C) (bC : b ∈ C) :
    let A' := insert b (A.erase a)
    A' ∪ C = A ∪ C ∧ A' ∩ C = insert b ((A ∩ C).erase a) := by
  dsimp
  constructor
  · ext i
    by_cases ib : i = b
    · subst i
      simp [bC]
    · by_cases ia : i = a
      · subst i
        simp [aC]
      · simp [ib, ia]
  · ext i
    by_cases ib : i = b
    · subst i
      simp [bC]
    · simp [ib, and_assoc]


/-- The overlap counts the common union axes and common intersection axes of two row pairs. -/
def carrierOverlap {k : ℕ} (A C B D : Finset (Fin k)) : ℕ :=
  ((A ∪ C) ∩ (B ∪ D)).card + ((A ∩ C) ∩ (B ∩ D)).card

private theorem take_heavier {k : ℕ}
    {w : Fin k → ℕ} {q : ℕ} {A : Finset (Fin k)} {a b : Fin k}
    (aA : a ∈ A) (bA : b ∉ A) (weight : w a ≤ w b) (win : winning w q A) :
    winning w q (insert b (A.erase a)) := by
  apply winning_insert_of_weight_le w q (A.erase a)
      (fun h => (mem_erase.mp h).1 rfl) (fun h => bA (mem_of_mem_erase h)) weight
  rwa [insert_erase aA]

/-- A heavier replacement can improve the carrier overlap while preserving minimum cost and row size. -/
theorem stronger_axis_increases_carrier_overlap {k r : ℕ}
    {w : Fin k → ℕ} {q : ℕ} {A C B D : Finset (Fin k)} {a b : Fin k}
    (positive : 0 < r) (mA : minimalWinner w q A) (mC : minimalWinner w q C)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
      carrierCost r A C ≤ carrierCost r S T)
    (aA : a ∈ A) (bA : b ∉ A) (weight : w a ≤ w b)
    (carrier :
      (a ∉ C ∧ a ∉ B ∪ D ∧ b ∉ C ∧ b ∈ B ∪ D) ∨
        (a ∈ C ∧ a ∉ B ∩ D ∧ b ∈ C ∧ b ∈ B ∩ D)) :
    let A' := insert b (A.erase a)
    minimalWinner w q A' ∧ A'.card = A.card ∧
      carrierCost r A' C = carrierCost r A C ∧
      carrierOverlap A' C B D = carrierOverlap A C B D + 1 := by
  dsimp
  let A' := insert b (A.erase a)
  have cA := count_replace aA bA
  have wA' := take_heavier aA bA weight mA.1
  have pair : carrierCost r A' C = carrierCost r A C ∧
      carrierOverlap A' C B D = carrierOverlap A C B D + 1 := by
    rcases carrier with ⟨aC, aOutside, bC, bOther⟩ | ⟨aC, aOutside, bC, bOther⟩
    · have bUnion : b ∉ A ∪ C := by simp [bA, bC]
      obtain ⟨hU, hI⟩ := singleton_exchange aC bUnion
      change A' ∪ C = _ at hU
      change A' ∩ C = _ at hI
      constructor
      · unfold carrierCost
        rw [hU, hI, count_replace (mem_union_left _ aA) bUnion]
      · unfold carrierOverlap
        rw [hU, hI, ← shared_gain bUnion aOutside bOther]
        omega
    · have bInter : b ∉ A ∩ C := by simp [bA]
      obtain ⟨hU, hI⟩ := duplicated_exchange (A := A) aC bC
      change A' ∪ C = _ at hU
      change A' ∩ C = _ at hI
      constructor
      · unfold carrierCost
        rw [hU, hI, count_replace (mem_inter.mpr ⟨aA, aC⟩) bInter]
      · unfold carrierOverlap
        rw [hU, hI, ← shared_gain bInter aOutside bOther]
        omega
  exact ⟨minimum_winner_replacement positive wA' mC pair.1 minimum, cA, pair⟩


theorem card_pair_optima_of_nested_carriers {k r : ℕ}
    {A B C D : Finset (Fin k)}
    (unions : A ∪ C ⊆ B ∪ D) (intersections : B ∩ D ⊆ A ∩ C)
    (ties : carrierCost r A C = carrierCost r B D) :
    ((B ∪ D) \ (A ∪ C)).card = r * ((A ∩ C) \ (B ∩ D)).card := by
  have hu := card_sdiff_add_card_eq_card unions
  have hi := congrArg (r * ·) (card_sdiff_add_card_eq_card intersections)
  rw [show ∀ a b : ℕ, r * (a + b) = r * a + r * b from Nat.mul_add r] at hi
  unfold carrierCost at ties
  omega

private theorem small_core_pair_obstruction {k n : ℕ} (w : Fin k → ℕ) (q : ℕ)
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (K B D : Finset (Fin k)) (x y u t v : Fin k)
    (xy : x ≠ y) (xu : x ≠ u) (yu : y ≠ u)
    (xB : x ∈ B) (yB : y ∈ B) (uB : u ∈ B) (vB : v ∉ B)
    (xD : x ∉ D) (yD : y ∉ D) (uD : u ∉ D)
    (vD : v ∈ D) (tD : t ∈ D) (tv : t ≠ v) (vK : v ∉ K)
    (subK : K ⊆ D) (pairSmall : K ∪ {v, t} ⊂ D)
    (Ax : winning w q (K ∪ {x, t})) (Cy : winning w q (K ∪ {y, t}))
    (minB : minimalWinner w q B) (minD : minimalWinner w q D) : False := by
  classical
  let X := D.erase v
  have tX : t ∈ X := mem_erase.mpr ⟨tv, tD⟩
  have kX : K ⊆ X := fun a ha => mem_erase.mpr ⟨fun h => vK (h ▸ ha), subK ha⟩
  have vX : v ∉ X := fun h => (mem_erase.mp h).1 rfl
  have Xsub : X ⊆ D := erase_subset v D
  have extend {a : Fin k} (positive : winning w q (K ∪ {a, t})) :
      winning w q (insert a X) := winning_upward w q (by
        intro b h
        rcases mem_union.mp h with hk | hpair
        · exact mem_insert_of_mem (kX hk)
        · rcases mem_insert.mp hpair with rfl | ht
          · exact mem_insert_self _ _
          · rw [mem_singleton.mp ht]
            exact mem_insert_of_mem tX) positive
  have wXv : winning w q (insert v X) := by
    rw [show insert v X = D from insert_erase vD]
    exact minD.1
  have smallLoses : ¬ winning w q (K ∪ {v, t}) := minD.2 _ pairSmall
  have lighter {a : Fin k} (aD : a ∉ D) (wa : winning w q (K ∪ {a, t})) :
      w v ≤ w a := by
    by_contra! h
    let base := insert t K
    have vBase : v ∉ base := by
      intro hv
      exact (mem_insert.mp hv).elim (fun e => tv e.symm) vK
    have aBase : a ∉ base := by
      intro ha
      exact aD ((mem_insert.mp ha).elim (fun e => e.symm ▸ tD) (fun z => subK z))
    have rearrange (j : Fin k) : K ∪ {j, t} = insert j base := by
      ext p
      simp [base]
    apply smallLoses
    rw [rearrange]
    exact winning_insert_of_weight_le w q base aBase vBase h.le (rearrange a ▸ wa)
  exact threshold_cross_exchange_obstructed w q rows complete bound X B x y u v
    xy xu yu (fun h => xD (Xsub h)) (fun h => yD (Xsub h)) (fun h => uD (Xsub h)) vX
    xB yB uB vB (minD.2 X (erase_ssubset vD)) (extend Ax) (extend Cy) wXv
    (lighter xD Ax) (lighter yD Cy) minB


private theorem two_twinned_small_rows_impossible {k n : ℕ} (w : Fin k → ℕ) (q : ℕ)
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (B D : Finset (Fin k)) (x y t : Fin k)
    (xy : x ≠ y) (xt : x ≠ t) (yt : y ≠ t)
    (xK : x ∉ B ∩ D) (yK : y ∉ B ∩ D) (tK : t ∉ B ∩ D)
    (xCover : x ∈ B ∪ D) (yCover : y ∈ B ∪ D) (tD : t ∈ D)
    (oddB : Odd (B \ (B ∩ D)).card) (oddD : Odd (D \ (B ∩ D)).card)
    (minA : minimalWinner w q ((B ∩ D) ∪ {x,t}))
    (minC : minimalWinner w q ((B ∩ D) ∪ {y,t}))
    (minB : minimalWinner w q B) (minD : minimalWinner w q D) : False := by
  classical
  let K := B ∩ D
  let B' := B \ K
  let D' := D \ K
  have tD' : t ∈ D' := mem_sdiff.mpr ⟨tD,tK⟩
  have inB' {u : Fin k} (hu : u ∈ B') : u ∈ B ∧ u ∉ D := by
    obtain ⟨ub, uk⟩ := mem_sdiff.mp hu
    exact ⟨ub, fun ud => uk (mem_inter.mpr ⟨ub,ud⟩)⟩
  have inD' {v : Fin k} (hv : v ∈ D') : v ∈ D ∧ v ∉ B := by
    obtain ⟨vd, vk⟩ := mem_sdiff.mp hv
    exact ⟨vd, fun vb => vk (mem_inter.mpr ⟨vb,vd⟩)⟩
  have subK : K ⊆ D := inter_subset_right
  have pair_disjoint {a b : Fin k} (ha : a ∉ K) (hb : b ∉ K) :
      Disjoint K ({a,b} : Finset (Fin k)) := by
    apply disjoint_left.mpr
    intro j jK jPair
    simp only [mem_insert, mem_singleton] at jPair
    rcases jPair with rfl | rfl
    · exact ha jK
    · exact hb jK
  have boundary_diff {a b : Fin k} (ha : a ∉ K) (hb : b ∉ K) :
      (K ∪ {a,b}) \ K = {a,b} := by
    have h := pair_disjoint ha hb
    rw [union_sdiff_left]
    exact sdiff_eq_self_iff_disjoint.mpr h.symm
  have outside {a : Fin k} (at' : a ≠ t) (aK : a ∉ K)
      (win : winning w q (K ∪ {a,t})) : a ∉ D := by
    intro aD
    have subset : K ∪ {a,t} ⊆ D := union_subset subK (by
      intro i h
      rcases mem_insert.mp h with rfl | h
      · exact aD
      · rw [mem_singleton.mp h]
        exact tD)
    have same : K ∪ {a,t} = D := by
      by_contra different
      exact minD.2 _ (Finset.ssubset_iff_subset_ne.mpr ⟨subset,different⟩) win
    have h := oddD
    change Odd D'.card at h
    unfold D' at h
    rw [← same, boundary_diff aK tK, card_pair at'] at h
    exact (by decide : ¬ Odd 2) h
  have xD := outside xt xK minA.1
  have yD := outside yt yK minC.1
  have xB' : x ∈ B' := mem_sdiff.mpr ⟨(mem_union.mp xCover).resolve_right xD, xK⟩
  have yB' : y ∈ B' := mem_sdiff.mpr ⟨(mem_union.mp yCover).resolve_right yD, yK⟩
  have sizeB : 2 < B'.card := by
    have h₂ := card_le_card (show ({x,y} : Finset (Fin k)) ⊆ B' by
      intro i h
      rcases mem_insert.mp h with rfl | h
      · exact xB'
      · rw [mem_singleton.mp h]
        exact yB')
    rw [card_pair xy] at h₂
    change Odd B'.card at oddB
    obtain ⟨z,hz⟩ := oddB
    omega
  have sizeD : 2 < D'.card := by
    have ne : D' ≠ {t} := by
      intro eq
      have full : D = K ∪ {t} := by
        have decomposed := sdiff_union_of_subset subK
        change D' ∪ K = D at decomposed
        rw [eq, union_comm] at decomposed
        exact decomposed.symm
      have proper : K ∪ {t} ⊂ K ∪ {x,t} := Finset.ssubset_iff_subset_ne.mpr ⟨by
        intro i hi
        rcases mem_union.mp hi with hk | ht
        · exact mem_union_left _ hk
        · exact mem_union_right _ (mem_insert_of_mem ht), by
        intro same
        have hx : x ∈ K ∪ {t} := by rw [same]; simp
        exact (mem_union.mp hx).elim xK (fun h => xt (mem_singleton.mp h))⟩
      exact minA.2 _ proper (full ▸ minD.1)
    have gt : 1 < D'.card := by
      have h := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨singleton_subset_iff.mpr tD', ne.symm⟩)
      simpa using h
    change Odd D'.card at oddD
    obtain ⟨z,hz⟩ := oddD
    omega
  have bMore : ({x,y} : Finset (Fin k)).card < B'.card := by rwa [card_pair xy]
  obtain ⟨u, uB', uNot⟩ := exists_mem_notMem_of_card_lt_card bMore
  have xu : x ≠ u := fun h => uNot (by simp [← h])
  have yu : y ≠ u := fun h => uNot (by simp [← h])
  have dMore : ({t} : Finset (Fin k)).card < D'.card := by simp; omega
  obtain ⟨v, vD', vNot⟩ := exists_mem_notMem_of_card_lt_card dMore
  have tv : t ≠ v := fun h => vNot (by simp [h])
  have vK : v ∉ K := (mem_sdiff.mp vD').2
  have pairSmall : K ∪ {v,t} ⊂ D := by
    have sub : K ∪ {v,t} ⊆ D := union_subset subK (by
      intro i h
      rcases mem_insert.mp h with rfl | h
      · exact (inD' vD').1
      · rw [mem_singleton.mp h]
        exact tD)
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sub, ?_⟩
    intro eq
    have eq' := boundary_diff vK tK
    change (K ∪ {v,t}) \ K = _ at eq'
    rw [eq] at eq'
    change D' = _ at eq'
    rw [eq', card_pair tv.symm] at sizeD
    omega
  exact small_core_pair_obstruction w q rows complete bound K B D x y u t v xy xu yu
    (inB' xB').1 (inB' yB').1 (inB' uB').1 (inD' vD').2 xD yD (inB' uB').2
    (inD' vD').1 tD tv vK subK pairSmall minA.1 minC.1 minB minD


/-- A one-axis gain in the intersection together with one private axis per
row gives the twinned-row obstruction for oppositely nested carriers. -/
theorem singleton_carriers_impossible {k n : ℕ} (w : Fin k → ℕ) (q : ℕ)
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (A B C D : Finset (Fin k))
    (unions : A ∪ C ⊆ B ∪ D) (intersections : B ∩ D ⊆ A ∩ C)
    (iCard : ((A ∩ C) \ (B ∩ D)).card = 1)
    (lCard : (A \ C).card = 1) (rCard : (C \ A).card = 1)
    (parityB : B.card % 2 ≠ A.card % 2) (parityD : D.card % 2 ≠ A.card % 2)
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D) : False := by
  classical
  let K := B ∩ D
  let I := (A ∩ C) \ K
  let L := A \ C
  let R := C \ A
  have LR : Disjoint L R := disjoint_left.mpr fun x hL hR =>
    (mem_sdiff.mp hL).2 (mem_sdiff.mp hR).1
  have IL : Disjoint I L := disjoint_left.mpr fun x hI hL =>
    (mem_sdiff.mp hL).2 (mem_inter.mp (mem_sdiff.mp hI).1).2
  have IR : Disjoint I R := disjoint_left.mpr fun x hI hR =>
    (mem_sdiff.mp hR).2 (mem_inter.mp (mem_sdiff.mp hI).1).1
  change I.card = 1 at iCard
  change L.card = 1 at lCard
  change R.card = 1 at rCard
  obtain ⟨t, tEq⟩ := card_eq_one.mp iCard
  obtain ⟨x, xEq⟩ := card_eq_one.mp lCard
  obtain ⟨y, yEq⟩ := card_eq_one.mp rCard
  have tI : t ∈ I := by rw [tEq]; simp
  have xL : x ∈ L := by rw [xEq]; simp
  have yR : y ∈ R := by rw [yEq]; simp
  have xy : x ≠ y := fun h => disjoint_left.mp LR xL (h.symm ▸ yR)
  have xt : x ≠ t := fun h => disjoint_left.mp IL tI (h ▸ xL)
  have yt : y ≠ t := fun h => disjoint_left.mp IR tI (h ▸ yR)
  have Ksub : K ⊆ A ∩ C := intersections
  have tAC : t ∈ A ∩ C := (mem_sdiff.mp tI).1
  have tN : t ∉ K := (mem_sdiff.mp tI).2
  have xN : x ∉ K := fun h => (mem_sdiff.mp xL).2 (mem_inter.mp (Ksub h)).2
  have yN : y ∉ K := fun h => (mem_sdiff.mp yR).2 (mem_inter.mp (Ksub h)).1
  have xCover := unions (mem_union_left _ (mem_sdiff.mp xL).1)
  have yCover := unions (mem_union_right _ (mem_sdiff.mp yR).1)
  have tCover := unions (mem_union_left _ (mem_inter.mp tAC).1)
  have acEq : A ∩ C = K ∪ {t} := by
    have h := sdiff_union_of_subset Ksub
    change I ∪ K = _ at h
    rw [tEq, union_comm] at h
    exact h.symm
  have aEq : A = K ∪ {x,t} := by
    have h : L ∪ (A ∩ C) = A := sdiff_union_inter A C
    rw [xEq, acEq] at h
    rw [← h]
    ext i
    simp only [mem_union, mem_insert, mem_singleton]
    tauto
  have cEq : C = K ∪ {y,t} := by
    have h : R ∪ (A ∩ C) = C := by
      simpa only [inter_comm C A] using sdiff_union_inter C A
    rw [yEq, acEq] at h
    rw [← h]
    ext i
    simp only [mem_union, mem_insert, mem_singleton]
    tauto
  have aCard : A.card = K.card + 2 := by
    have apart : Disjoint K ({x,t} : Finset (Fin k)) := by
      apply disjoint_left.mpr
      intro j jK pair
      simp only [mem_insert, mem_singleton] at pair
      rcases pair with rfl | rfl
      · exact xN jK
      · exact tN jK
    rw [aEq, card_union_of_disjoint apart, card_pair xt]
  have oddB : Odd (B \ K).card := by
    have h := card_sdiff_add_card_eq_card (inter_subset_left : K ⊆ B)
    change (B \ K).card + K.card = B.card at h
    rw [Nat.odd_iff]
    omega
  have oddD : Odd (D \ K).card := by
    have h := card_sdiff_add_card_eq_card (inter_subset_right : K ⊆ D)
    change (D \ K).card + K.card = D.card at h
    rw [Nat.odd_iff]
    omega
  rcases mem_union.mp tCover with tB | tD
  · exact two_twinned_small_rows_impossible w q rows complete bound D B x y t xy xt yt
      (by simpa [K, inter_comm] using xN) (by simpa [K, inter_comm] using yN)
      (by simpa [K, inter_comm] using tN)
      (by simpa [union_comm] using xCover) (by simpa [union_comm] using yCover) tB
      (by simpa [K, inter_comm] using oddD) (by simpa [K, inter_comm] using oddB)
      (by rw [inter_comm]; exact aEq ▸ mA) (by rw [inter_comm]; exact cEq ▸ mC) mD mB
  · exact two_twinned_small_rows_impossible w q rows complete bound B D x y t xy xt yt
      xN yN tN xCover yCover tD oddB oddD (aEq ▸ mA) (cEq ▸ mC) mB mD

/-- Tied pairs with oppositely nested carriers and opposite parity require at least radius plus five axes. -/
theorem threshold_narrow_radius_for_nested_pair_gap {k n r : ℕ}
    (w : Fin k → ℕ) (q : ℕ) (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (A B C D : Finset (Fin k)) (ne : A ≠ C)
    (unions : A ∪ C ⊆ B ∪ D) (intersections : B ∩ D ⊂ A ∩ C)
    (ties : carrierCost r A C = carrierCost r B D)
    (parityAC : A.card % 2 = C.card % 2)
    (parityB : B.card % 2 ≠ A.card % 2) (parityD : D.card % 2 ≠ A.card % 2)
    (mA : minimalWinner w q A) (mB : minimalWinner w q B)
    (mC : minimalWinner w q C) (mD : minimalWinner w q D)
    (hr : 3 ≤ r) : r + 5 ≤ k := by
  classical
  by_contra! hk
  let K := B ∩ D
  let I := (A ∩ C) \ K
  let U := (B ∪ D) \ (A ∪ C)
  let L := A \ C
  let R := C \ A
  have Ipos : 0 < I.card := by
    rw [card_pos]
    by_contra! h
    exact (Finset.ssubset_iff_subset_ne.mp intersections).2
      (subset_antisymm intersections.subset (sdiff_eq_empty_iff_subset.mp h))
  have Lpos : 0 < L.card := by
    rw [card_pos]
    by_contra! h
    have sub : A ⊆ C := sdiff_eq_empty_iff_subset.mp h
    exact mC.2 A (Finset.ssubset_iff_subset_ne.mpr ⟨sub, ne⟩) mA.1
  have Rpos : 0 < R.card := by
    rw [card_pos]
    by_contra! h
    have sub : C ⊆ A := sdiff_eq_empty_iff_subset.mp h
    exact mA.2 C (Finset.ssubset_iff_subset_ne.mpr ⟨sub, ne.symm⟩) mC.1
  have UI : U.card = r * I.card := card_pair_optima_of_nested_carriers unions intersections.subset ties
  have IU : Disjoint I U := disjoint_left.mpr fun x hI hU =>
    (mem_sdiff.mp hU).2 (mem_union_left _ (mem_inter.mp (mem_sdiff.mp hI).1).1)
  have LR : Disjoint L R := disjoint_left.mpr fun x hL hR =>
    (mem_sdiff.mp hL).2 (mem_sdiff.mp hR).1
  have IL : Disjoint I L := disjoint_left.mpr fun x hI hL =>
    (mem_sdiff.mp hL).2 (mem_inter.mp (mem_sdiff.mp hI).1).2
  have IR : Disjoint I R := disjoint_left.mpr fun x hI hR =>
    (mem_sdiff.mp hR).2 (mem_inter.mp (mem_sdiff.mp hI).1).1
  have UL : Disjoint U L := disjoint_left.mpr fun x hU hL =>
    (mem_sdiff.mp hU).2 (mem_union_left _ (mem_sdiff.mp hL).1)
  have UR : Disjoint U R := disjoint_left.mpr fun x hU hR =>
    (mem_sdiff.mp hU).2 (mem_union_right _ (mem_sdiff.mp hR).1)
  have count := card_le_univ (I ∪ U ∪ (L ∪ R))
  rw [card_union_of_disjoint (disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨IL,IR⟩, disjoint_union_right.mpr ⟨UL,UR⟩⟩),
    card_union_of_disjoint IU, card_union_of_disjoint LR, Fintype.card_fin, UI] at count
  have iCard : I.card = 1 := by
    by_contra ne
    have more : 2 ≤ I.card := by omega
    have times := Nat.mul_le_mul_left r more
    omega
  have lCount : L.card + (A ∩ C).card = A.card := card_sdiff_add_card_inter A C
  have rCount : R.card + (A ∩ C).card = C.card := by
    simpa only [inter_comm C A] using card_sdiff_add_card_inter C A
  have lCard : L.card = 1 := by
    rw [iCard, Nat.mul_one] at count
    omega
  have rCard : R.card = 1 := by
    rw [iCard, Nat.mul_one] at count
    omega
  exact singleton_carriers_impossible w q rows complete bound A B C D unions
    intersections.subset iCard lCard rCard parityB parityD mA mB mC mD

end D5.S3.Combinatorics.Polycubes.ThresholdPairCarriers
