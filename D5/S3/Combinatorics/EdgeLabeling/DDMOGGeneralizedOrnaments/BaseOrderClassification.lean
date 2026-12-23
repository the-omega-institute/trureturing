/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGGeneralizedOrnaments/BaseOrderClassification
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGGeneralizedOrnaments/BaseOrderClassification
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [lake/module/D5.S3.Combinatorics.EdgeLabeling.DDMOGGeneralizedOrnaments]
   utility: none
   digest: Exact base orders for generalized zero-internal-arc ornaments. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGGeneralizedOrnaments

/-!
# Base orders for zero-internal-arc DDMOG ornaments

admission_basis: escape-witness
proof_shape: content — zero_base_orders_classification.
escape_witness: five_high_lower derives a triangular parity obstruction from the
common nonzero column of balanced five-entry rows. six_high_rows constructs
full attachment in the exceptional residues with six columns.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGGeneralizedOrnaments

open AceskaLortRippergerSparsest14 Finset

open private contribution join_weight_base join_weight_high label shifted_label_bijOn
  label_consecutive consecutive_join empty_weight empty_edgeCount high_labels exists_high_indices
  sign sign_bounds sign_ne_zero contribution_eq_sum balanced_base_row
  weight_high_eq_cross pairIn pattern four_row triangular_odd sum_consecutive_labels
  from D5.S3.Combinatorics.EdgeLabeling.DDMOGGeneralizedOrnaments.Foundation

open private sign_of_values
  from D5.S3.Combinatorics.EdgeLabeling.DDMOGGeneralizedOrnaments

private def rowMoment {k : ℕ} (n : ℤ) (row : Fin k → ℤ) : ℤ :=
  ∑ j, row j * (n + label j)

private theorem rowMoment_shift {k : ℕ} (n m : ℤ) (row : Fin k → ℤ) :
    rowMoment n row = rowMoment m row + (∑ j, row j) * (n - m) := by
  rw [rowMoment, rowMoment, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [← mul_add]
  congr 1
  omega

private def decode (a : Fin 3) : ℤ := (a.val : ℤ) - 1

set_option maxRecDepth 2048 in
private theorem five_row_certificate :
    ∀ a : Fin 5 → Fin 3,
      let count := ∑ j, decode (a j)
      let moment := rowMoment 5 (decode ∘ a)
      (0 < count → 0 < moment) ∧ (count < 0 → moment < 0) ∧
        (moment = 0 → a 1 = 1 → ∀ j, a j = 1) := by
  decide

-- At the smallest allowed base, a nonzero count already forces the moment
-- to have its sign. Increasing the base adds a multiple of that same count.
private theorem active_five_row (n : ℕ) (hn : 5 ≤ n) (row : Fin 5 → ℤ)
    (hr : ∀ j, -1 ≤ row j ∧ row j ≤ 1)
    (hz : rowMoment n row = 0) (ha : ∃ j, row j ≠ (0 : ℤ)) :
    row 1 = 1 ∨ row 1 = -1 := by
  let a (j : Fin 5) : Fin 3 := ⟨(row j + 1).toNat, by have := hr j; omega⟩
  have hdecode (j : Fin 5) : decode (a j) = row j := by
    have := hr j
    dsimp [a, decode]
    omega
  have hd : decode ∘ a = row := funext hdecode
  obtain ⟨hpos, hneg, hcol⟩ := five_row_certificate a
  simp only [hdecode, hd] at hpos hneg hcol
  have hshift := rowMoment_shift (n : ℤ) 5 row
  rw [hz] at hshift
  have hc : (∑ j, row j) = 0 := by
    rcases lt_trichotomy (∑ j, row j) 0 with h | h | h
    · have := mul_nonpos_of_nonpos_of_nonneg h.le (show 0 ≤ (n : ℤ) - 5 by omega)
      have := hneg h
      omega
    · exact h
    · have := mul_nonneg h.le (show 0 ≤ (n : ℤ) - 5 by omega)
      have := hpos h
      omega
  have h5 : rowMoment 5 row = 0 := by simpa [hc, eq_comm] using hshift
  have hnz : row 1 ≠ 0 := by
    intro hzero
    have ha1 : a 1 = 1 := by
      apply Fin.ext
      have h := hdecode 1
      change ((a 1).val : ℤ) - 1 = row 1 at h
      omega
    obtain ⟨j, hj⟩ := ha
    apply hj
    rw [← hdecode, hcol h5 ha1 j]
    rfl
  have := hr 1
  omega

section Bounds

variable {V W : Type} [Fintype V] [Fintype W]
  {s : ℕ} {G : Digraph V} {g : V → ℤ} {H : Digraph W} {h : W → ℤ}
  {P : V → W → Prop} {Q : W → V → Prop}

private theorem signed_row_balance (A : Attachment s G g H h P Q) {k : ℕ}
    (e : Fin k ≃ W) (he : ∀ j, h (e j) = (Fintype.card V : ℤ) + label j) (v : V) :
    rowMoment (Fintype.card V : ℤ) (fun j => sign (Q (e j) v) (P v (e j))) = 0 := by
  unfold rowMoment
  simp only [← he]
  exact (e.sum_comp (fun x => sign (Q x v) (P v x) * h x)).trans (balanced_base_row A v)

private theorem signed_row_active (A : Attachment s G g H h P Q) {k : ℕ}
    (e : Fin k ≃ W) (v : V) :
    (∃ j, sign (Q (e j) v) (P v (e j)) ≠ 0) ↔ v ∈ sites P Q := by
  classical
  have harc (x : W) : sign (Q x v) (P v x) ≠ 0 ↔ P v x ∨ Q x v := by
    rw [or_comm]
    apply sign_ne_zero
    rintro ⟨hq, hp⟩
    exact (asymm_def.mp A.oriented
      (show (join G H P Q).Adj (.inr x) (.inl v) from hq)) hp
  simp only [sites, mem_filter, mem_univ, true_and, harc]
  exact e.exists_congr (fun _ => Iff.rfl)

private theorem ornament_empty (hz : edgeCount H = 0) : H = ⊥ := by
  classical
  ext x y
  refine ⟨fun hxy => ?_, False.elim⟩
  have hpos : 0 < edgeCount H := Fintype.card_pos_iff.mpr ⟨⟨(x, y), hxy⟩⟩
  omega

private theorem five_high_lower (A : Attachment s G g H h P Q) (hs : 3 ≤ s)
    (hk : Fintype.card W = 5) (hz : edgeCount H = 0)
    (hres : s % 4 = 1 ∨ s % 4 = 2) : s + 1 ≤ Fintype.card V := by
  classical
  have hle : s ≤ Fintype.card V := A.card_sites ▸ card_le_univ (sites P Q)
  by_contra! hlt
  have hn : Fintype.card V = s := by omega
  have hn5 : 5 ≤ Fintype.card V := by omega
  have hall : sites P Q = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, A.card_sites, hn]
  obtain ⟨e, he⟩ := exists_high_indices (Fintype.card V) 5 (hk ▸ high_labels A)
  let b (v : V) := sign (Q (e 1) v) (P v (e 1))
  have hb (v : V) : b v = 1 ∨ b v = -1 :=
    active_five_row _ hn5 (fun j => sign (Q (e j) v) (P v (e j)))
      (fun _ => sign_bounds _ _) (signed_row_balance A e he v)
      ((signed_row_active A e v).mpr (hall ▸ mem_univ v))
  have hbal : (∑ v, b v * g v) = 0 := by
    simpa [hall, b, ornament_empty hz, empty_weight] using (weight_high_eq_cross A (e 1)).symm
  have hparity (v : V) : g v = b v * g v + 2 * (if b v = -1 then g v else 0) := by
    rcases hb v with hv | hv
    · simp [hv]
    · simp [hv]
      omega
  have heven : (∑ v, g v) = 2 * ∑ v, if b v = -1 then g v else 0 := by
    calc
      (∑ v, g v) = ∑ v, (b v * g v + 2 * (if b v = -1 then g v else 0)) :=
        sum_congr rfl (fun v _ => hparity v)
      _ = _ := by rw [sum_add_distrib, hbal, zero_add, mul_sum]
  rw [sum_consecutive_labels A.baseDDM.1, hn] at heven
  have hodd := triangular_odd hres
  omega

end Bounds

private def rowCount {k : ℕ} (row : Fin k → ℤ) : ℕ :=
  if ∃ j, row j ≠ 0 then 1 else 0

private structure BalancedRows (n k s : ℕ) where
  entry : Fin n → Fin k → ℤ
  entries (v : Fin n) (j : Fin k) : -1 ≤ entry v j ∧ entry v j ≤ 1
  active : (∑ v, rowCount (entry v)) = s
  row_count (v : Fin n) : (∑ j, entry v j) = 0
  row_moment (v : Fin n) : rowMoment 0 (entry v) = 0
  column_moment (j : Fin k) : (∑ v, entry v j * label v) = 0

private theorem four_high_rows {s : ℕ} (hs : 3 ≤ s) :
    Nonempty (BalancedRows (fourHighBaseOrder s) 4 s) := by
  classical
  have hfour := ((counts_classification s 4 (by omega)).2.2.2.2.2 hs rfl).2
  obtain ⟨V, W, _, _, G, g, H, h, P, Q, hn, _, hk, A, hz⟩ := hfour
  obtain ⟨base, hb⟩ := exists_high_indices 0 (Fintype.card V)
    (by simpa [IsConsecutiveLabeling] using A.baseDDM.1)
  obtain ⟨high, hh⟩ := exists_high_indices (Fintype.card V) 4 (hk ▸ high_labels A)
  let r (v : Fin (Fintype.card V)) (j : Fin 4) := sign (Q (high j) (base v)) (P (base v) (high j))
  have hpattern : (∑ j, pattern j) = 0 := by
    simp [pattern, pairIn, Fin.sum_univ_succ]
  have hcount (v : Fin (Fintype.card V)) : (∑ j, r v j) = 0 := by
    by_cases ha : ∃ j, r v j ≠ 0
    · have hn' : 2 ≤ Fintype.card V := by
        rw [hn]
        unfold fourHighBaseOrder
        split <;> omega
      obtain ⟨ε, _, hε⟩ := four_row _ hn' (r v) (fun _ => sign_bounds _ _)
        (signed_row_balance A high hh (base v)) ha
      simp_rw [hε, ← mul_sum, hpattern, mul_zero]
    · push Not at ha
      simp [ha]
  suffices Nonempty (BalancedRows (Fintype.card V) 4 s) by rwa [hn] at this
  refine ⟨⟨r, fun _ _ => sign_bounds _ _, ?_, hcount, ?_, ?_⟩⟩
  · have he (i : Fin (Fintype.card V)) :
        rowCount (r i) = if base i ∈ sites P Q then 1 else 0 := by
      change (if ∃ j, r i j ≠ 0 then 1 else 0) = _
      have hiff : (∃ j, r i j ≠ 0) ↔ base i ∈ sites P Q := signed_row_active A high (base i)
      by_cases hv : base i ∈ sites P Q
      · rw [ite_eq_left (hiff.mpr hv), ite_eq_left hv]
      · rw [ite_eq_right (fun ha => hv (hiff.mp ha)), ite_eq_right hv]
    simp only [he]
    rw [base.sum_comp (fun v => if v ∈ sites P Q then (1 : ℕ) else 0), sum_boole]
    simpa using A.card_sites
  · intro v
    have hshift := rowMoment_shift (Fintype.card V : ℤ) 0 (r v)
    rw [hcount v, zero_mul, add_zero] at hshift
    exact hshift.symm.trans (signed_row_balance A high hh (base v))
  · intro j
    have hcol := (weight_high_eq_cross A (high j)).symm
    rw [ornament_empty hz, empty_weight] at hcol
    have hfull : (∑ v ∈ sites P Q, sign (Q (high j) v) (P v (high j)) * g v) =
        ∑ v, sign (Q (high j) v) (P v (high j)) * g v := by
      apply sum_subset (subset_univ _)
      intro v _ hv
      have hnz : sign (Q (high j) v) (P v (high j)) = 0 := by
        by_contra hne
        exact hv ((signed_row_active A high v).mp ⟨j, hne⟩)
      rw [hnz, zero_mul]
    rw [hfull, ← base.sum_comp (fun v => sign (Q (high j) v) (P v (high j)) * g v)] at hcol
    simpa [r, hb] using hcol

private def rowA : Fin 6 → ℤ := ![1, -1, 0, 0, -1, 1]
private def rowB : Fin 6 → ℤ := ![0, 0, 1, -1, -1, 1]
private def rowC : Fin 6 → ℤ := rowA - rowB
private def seedFive : Fin 5 → Fin 6 → ℤ := ![rowA, -rowB, rowC, -rowA, rowB]
private def seedSix : Fin 6 → Fin 6 → ℤ := ![rowB, rowA, rowC, -rowB, -rowA, rowB]
private def fourRowTail : Fin 4 → Fin 6 → ℤ := ![rowA, -rowA, -rowA, rowA]

-- Append rows with moments calculated at their new base labels.
private def appendRows {n k s t a : ℕ} (R : BalancedRows n k s) (tail : Fin t → Fin k → ℤ)
    (hentry : ∀ i j, -1 ≤ tail i j ∧ tail i j ≤ 1)
    (hactive : (∑ i, rowCount (tail i)) = a)
    (hcount : ∀ i, (∑ j, tail i j) = 0)
    (hmoment : ∀ i, rowMoment 0 (tail i) = 0)
    (hcol : ∀ j, (∑ i, tail i j * label (i.natAdd n)) = 0) :
    BalancedRows (n + t) k (s + a) where
  entry := Fin.addCases R.entry tail
  entries i := Fin.addCases (motive := fun v => ∀ j : Fin k,
    (-1 : ℤ) ≤ Fin.addCases R.entry tail v j ∧ Fin.addCases R.entry tail v j ≤ (1 : ℤ))
    (fun v => by simpa using R.entries v) (fun v => by simpa using hentry v) i
  active := by rw [Fin.sum_univ_add]; simp [R.active, hactive]
  row_count := Fin.addCases (motive := fun v =>
    (∑ j : Fin k, Fin.addCases R.entry tail v j) = (0 : ℤ))
    (fun v => by simpa using R.row_count v) (fun v => by simpa using hcount v)
  row_moment := Fin.addCases (motive := fun v => rowMoment 0 (Fin.addCases R.entry tail v) = 0)
    (fun v => by simpa using R.row_moment v) (fun v => by simpa using hmoment v)
  column_moment j := by
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, hcol, add_zero]
    exact R.column_moment j

private theorem six_high_rows (s : ℕ) (hs : 3 ≤ s) (hr : s % 4 = 1 ∨ s % 4 = 2) :
    Nonempty (BalancedRows s 6 s) := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hsmall : s ≤ 6
    · have he : s = 5 ∨ s = 6 := by omega
      rcases he with rfl | rfl
      · exact ⟨⟨seedFive, by decide, by decide, by decide, by decide, by decide⟩⟩
      · exact ⟨⟨seedSix, by decide, by decide, by decide, by decide, by decide⟩⟩
    · obtain ⟨R⟩ := ih (s - 4) (by omega) (by omega) (by omega)
      have hcol (j : Fin 6) : (∑ i, fourRowTail i j * label (i.natAdd (s - 4))) = 0 := by
        simp [fourRowTail, label, Fin.sum_univ_succ, mul_add]
        omega
      have h := appendRows R fourRowTail (a := 4) (by decide) (by decide)
        (by decide) (by decide) hcol
      exact ⟨(show s - 4 + 4 = s by omega) ▸ h⟩

private def BalancedRows.padRows {n k s : ℕ} (R : BalancedRows n k s) (u : ℕ) :
    BalancedRows (n + u) k s :=
  Nat.add_zero s ▸ appendRows R (fun _ : Fin u => 0) (a := 0)
    (by simp) (by simp [rowCount]) (by simp) (by simp [rowMoment]) (by simp)

private def BalancedRows.padColumns {n k s : ℕ} (R : BalancedRows n k s) (t : ℕ) :
    BalancedRows n (k + t) s where
  entry v := Fin.addCases (R.entry v) (fun _ => 0)
  entries v := Fin.addCases (motive := fun j =>
    (-1 : ℤ) ≤ Fin.addCases (R.entry v) (fun _ : Fin t => 0) j ∧
      Fin.addCases (R.entry v) (fun _ : Fin t => 0) j ≤ (1 : ℤ))
    (fun j => by simpa using R.entries v j) (by simp)
  active := by
    have he (v : Fin n) : rowCount (Fin.addCases (R.entry v) (fun _ : Fin t => 0)) =
        rowCount (R.entry v) := by
      have h : (∃ j, Fin.addCases (R.entry v) (fun _ : Fin t => 0) j ≠ (0 : ℤ)) ↔
          ∃ j, R.entry v j ≠ 0 := by
        constructor
        · rintro ⟨j, hj⟩
          exact Fin.addCases (motive := fun i =>
            Fin.addCases (R.entry v) (fun _ : Fin t => 0) i ≠ (0 : ℤ) → ∃ x, R.entry v x ≠ 0)
            (fun i hi => ⟨i, by simpa using hi⟩) (by simp) j hj
        · rintro ⟨j, hj⟩
          exact ⟨j.castAdd t, by simpa using hj⟩
      simp only [rowCount, h]
    simpa only [he] using R.active
  row_count v := by
    rw [Fin.sum_univ_add]
    simp [R.row_count v]
  row_moment v := by
    rw [rowMoment, Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, zero_mul, sum_const_zero, add_zero]
    exact R.row_moment v
  column_moment := Fin.addCases (motive := fun j =>
    (∑ v, Fin.addCases (R.entry v) (fun _ : Fin t => 0) j * label v) = 0)
    (fun j => by simpa using R.column_moment j) (by simp)

private theorem BalancedRows.to_edgeless {n k s : ℕ} (R : BalancedRows n k s) :
    n ∈ ZeroBaseOrders s k true := by
  classical
  let g : Fin n → ℤ := label
  let h (j : Fin k) := (n : ℤ) + label j
  let P (v : Fin n) (j : Fin k) := R.entry v j = -1
  let Q (j : Fin k) (v : Fin n) := R.entry v j = 1
  have hsign (v : Fin n) (j : Fin k) :
      sign (Q j v) (P v j) = R.entry v j ∧ sign (P v j) (Q j v) = -R.entry v j := by
    apply sign_of_values
    have := R.entries v j
    omega
  have hsites : (sites P Q).card = s := by
    have he (v : Fin n) : v ∈ sites P Q ↔ ∃ j, R.entry v j ≠ 0 := by
      simp only [sites, mem_filter, mem_univ, true_and, P, Q]
      apply exists_congr
      intro j
      have := R.entries v j
      omega
    rw [← R.active]
    simp only [rowCount, ← he, sum_boole, Nat.cast_id]
    congr 1
    ext v
    simp
  have hh : Set.BijOn h Set.univ
      (Set.Icc ((Fintype.card (Fin n) : ℤ) + 1)
        ((Fintype.card (Fin n) : ℤ) + Fintype.card (Fin k))) := by
    simpa only [Fintype.card_fin] using shifted_label_bijOn n k
  refine ⟨Fin n, Fin k, inferInstance, inferInstance, ⊥, g, ⊥, h, P, Q,
    Fintype.card_fin n, fun _ => rfl, Fintype.card_fin k,
    ⟨⟨label_consecutive n, 0, empty_weight g⟩, ?_,
      ⟨consecutive_join (label_consecutive n) hh, 0, ?_⟩, hsites⟩, empty_edgeCount⟩
  · apply asymm_def.mpr
    rintro (v | j) (w | i) ha hb
    · exact ha.elim
    · have hp : R.entry v i = -1 := ha
      have hq : R.entry v i = 1 := hb
      omega
    · have hq : R.entry w j = 1 := ha
      have hp : R.entry w j = -1 := hb
      omega
    · exact ha.elim
  · rintro (v | j)
    · rw [join_weight_base, empty_weight, zero_add, contribution_eq_sum]
      simp only [fun j => (hsign v j).1]
      exact (rowMoment_shift n 0 (R.entry v)).trans (by simp [R.row_count, R.row_moment])
    · rw [join_weight_high, empty_weight, zero_add, contribution_eq_sum]
      simp only [fun v => (hsign v j).2, g, neg_mul, sum_neg_distrib, R.column_moment,
        neg_zero, Nat.cast_zero]

private theorem attain_from_rows {n k s n' k' : ℕ}
    (rows : Nonempty (BalancedRows n k s)) (hn : n ≤ n') (hk : k ≤ k') :
    n' ∈ ZeroBaseOrders s k' true := by
  obtain ⟨R⟩ := rows
  have hw := ((R.padRows (n' - n)).padColumns (k' - k)).to_edgeless
  simpa only [Nat.add_sub_of_le hn, Nat.add_sub_of_le hk] using hw

private theorem edgeless_subset (s k : ℕ) : ZeroBaseOrders s k true ⊆ ZeroBaseOrders s k false := by
  rintro n ⟨V, W, _, _, G, g, H, h, P, Q, hn, _, hk, A, hz⟩
  exact ⟨V, W, _, _, G, g, H, h, P, Q, hn, by simp, hk, A, hz⟩

/-- The least base order with zero internal ornament arcs for `s ≥ 3` and `k ≥ 4`. -/
def zeroBaseOrderEndpoint (s k : ℕ) : ℕ :=
  if k ≤ 5 ∧ (s % 4 = 1 ∨ s % 4 = 2) then s + 1 else s

/-- For at least three sites and at least four high vertices, the unrestricted and
edgeless base-order sets have the same sharp lower endpoint. -/
theorem zero_base_orders_classification :
    let orders := fun p : ℕ × ℕ => ZeroBaseOrders p.1 p.2
    ∀ s k : ℕ, 3 ≤ s → 4 ≤ k →
      let least := zeroBaseOrderEndpoint s k
      (orders (s, k)) false = Set.Ici least ∧ (orders (s, k)) true = Set.Ici least := by
  dsimp only
  intro s k hs hk
  let least := zeroBaseOrderEndpoint s k
  change ZeroBaseOrders s k false = Set.Ici least ∧ ZeroBaseOrders s k true = Set.Ici least
  have lower : ZeroBaseOrders s k false ⊆ Set.Ici least := by
    intro n hn
    by_cases hk4 : k = 4
    · subst k
      have hfour := ((counts_classification s 4 (by omega)).2.2.2.2.2 hs rfl).1
      have he : least = fourHighBaseOrder s := by
        dsimp [least, zeroBaseOrderEndpoint, fourHighBaseOrder]
        split <;> split <;> omega
      exact he ▸ hfour.2 hn
    · obtain ⟨V, W, _, _, G, g, H, h, P, Q, hn, _, hkw, A, hz⟩ := hn
      change least ≤ n
      have hle : s ≤ Fintype.card V := A.card_sites ▸ card_le_univ (sites P Q)
      unfold least zeroBaseOrderEndpoint
      split
      · rename_i hr
        exact hn ▸ five_high_lower A hs (by omega) hz hr.2
      · omega
  have upper : Set.Ici least ⊆ ZeroBaseOrders s k true := by
    intro n hn
    change least ≤ n at hn
    by_cases hr : s % 4 = 1 ∨ s % 4 = 2
    · by_cases hsmall : k ≤ 5
      · have hbase : fourHighBaseOrder s = least := by
          simp [least, zeroBaseOrderEndpoint, hsmall, hr, fourHighBaseOrder, show ¬ (s % 4 = 0 ∨ s % 4 = 3) by omega]
        exact attain_from_rows (four_high_rows hs) (hbase ▸ hn) hk
      · exact attain_from_rows (six_high_rows s hs hr)
          (by simpa [least, zeroBaseOrderEndpoint, hsmall] using hn) (by omega)
    · have hbase : fourHighBaseOrder s = least := by
        simp [least, zeroBaseOrderEndpoint, hr, fourHighBaseOrder, show s % 4 = 0 ∨ s % 4 = 3 by omega]
      exact attain_from_rows (four_high_rows hs) (hbase ▸ hn) hk
  exact ⟨Set.Subset.antisymm lower (upper.trans (edgeless_subset s k)),
    Set.Subset.antisymm ((edgeless_subset s k).trans lower) upper⟩

end D5.S3.Combinatorics.EdgeLabeling.DDMOGGeneralizedOrnaments
