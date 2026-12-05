/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGGeneralizedOrnaments/BaseOrderClassification
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGGeneralizedOrnaments/BaseOrderClassification
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: ["D5/S3/Combinatorics/EdgeLabeling/DDMOGGeneralizedOrnaments.counts_classification"]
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
  sign sign_bounds sign_ne_zero contribution_eq_sum balanced_base_row reverse_sign
  weight_high_eq_cross pattern four_row triangular_odd sum_consecutive_labels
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
    (hz : rowMoment n row = 0) (ha : ∃ j, row j ≠ 0) :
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

end D5.S3.Combinatorics.EdgeLabeling.DDMOGGeneralizedOrnaments
