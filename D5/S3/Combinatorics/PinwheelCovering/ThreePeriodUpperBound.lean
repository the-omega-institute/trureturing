/- GID: D5/S3/Combinatorics/PinwheelCovering/ThreePeriodUpperBound
   generality: G
   mirror-B: D5/B/S3/Combinatorics/PinwheelCovering/ThreePeriodUpperBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Order.Floor.Div]
   utility: none
   digest: Jalan's density upper bound for at most three distinct periods on integer slots. -/

import D5.S3.Combinatorics.PinwheelCovering.PeriodicCalendar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! The upper bound in Jalan's Theorem 1.1, with a finite check in the small-period range. -/

namespace D5.S3.Combinatorics.PinwheelCovering

private def secondFold (a b x y c : ℕ) : ℕ :=
  let qb := (b * (a - x)) ⌈/⌉ a
  (((c * (a - x)) ⌈/⌉ a) * (qb - y)) ⌈/⌉ qb

private def exceptional (a b x y : ℕ) : Prop :=
  (a, b, x, y) = (3, 5, 1, 3) ∨ (a, b, x, y) = (4, 7, 1, 5) ∨
    (a, b, x, y) = (5, 7, 2, 4)

private def slope (a b x y : ℕ) : ℚ :=
  let qb := (b * (a - x)) ⌈/⌉ a
  ((a - x : ℕ) : ℚ) / a * (((qb - y : ℕ) : ℚ) / qb)

private def firstError (a b x y : ℕ) : ℚ :=
  let qb := (b * (a - x)) ⌈/⌉ a
  ((a - 1 : ℕ) : ℚ) / a * (((qb - y : ℕ) : ℚ) / qb)

private def residualShare (a b x y : ℕ) : ℚ :=
  13 / 12 - (x : ℚ) / a - (y : ℚ) / b

private def unitFolds (a b x y : ℕ) : Prop :=
  let qb := (b * (a - x)) ⌈/⌉ a
  a - x = 1 ∧ qb - y = 1 ∧ (1 : ℚ) / (a * qb) ≤ residualShare a b x y

private def shortCheck (a b x y c : ℕ) : Prop :=
  (secondFold a b x y c - 1) * (12 * a * b) + (12 * x * b + 12 * y * a) * c <
    13 * a * b * c

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 1024 in
private theorem small_prefix_check (b : Fin 12) :
    ∀ a x y : Fin 12,
      2 ≤ a.val → a.val < b.val → 0 < x.val → x.val < a.val →
      0 < y.val → y.val < (b.val * (a.val - x.val)) ⌈/⌉ a.val →
      exceptional a.val b.val x.val y.val ∨ unitFolds a.val b.val x.val y.val ∨
        (firstError a.val b.val x.val y.val ≤
          (residualShare a.val b.val x.val y.val - slope a.val b.val x.val y.val) * 45 ∧
          (∀ c : Fin 45, b.val < c.val → shortCheck a.val b.val x.val y.val c.val)) := by
  fin_cases b <;>
    dsimp only [exceptional, unitFolds, shortCheck, firstError, slope, residualShare, secondFold] <;>
    decide +kernel

private theorem two_unit_folds_le {a b x y c z : ℕ} (ha : 0 < a)
    (hxa : x < a) (hb : 0 < b) (hc : 0 < c) (hunit : unitFolds a b x y)
    (hd : (13 / 12 : ℚ) ≤ (x : ℚ) / a + (y : ℚ) / b + (z : ℚ) / c) :
    secondFold a b x y c ≤ z := by
  let qb := (b * (a - x)) ⌈/⌉ a
  obtain ⟨hax, hby, hr⟩ := hunit
  change qb - y = 1 at hby
  have hqb : 0 < qb := foldPeriod_pos hxa hb
  have hcQ : (0 : ℚ) < c := by exact_mod_cast hc
  have habQ : (0 : ℚ) < (a : ℚ) * qb := mul_pos (by exact_mod_cast ha) (by exact_mod_cast hqb)
  have hshare : (1 : ℚ) / ((a : ℚ) * qb) ≤ (z : ℚ) / c :=
    hr.trans (by unfold residualShare; linarith)
  have hmul : (c : ℚ) ≤ (a : ℚ) * qb * z := by
    have h := (div_le_div_iff₀ habQ hcQ).mp hshare
    simpa only [one_mul, mul_comm (z : ℚ)] using h
  change (((c * (a - x)) ⌈/⌉ a) * (qb - y)) ⌈/⌉ qb ≤ z
  rw [hax, hby, mul_one, mul_one, ceilDiv_le_iff_le_mul hqb, ceilDiv_le_iff_le_mul ha]
  rw [← mul_assoc]
  exact_mod_cast hmul

private theorem two_folds_le_of_short_check {a b x y c z : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hcheck : shortCheck a b x y c)
    (hd : (13 / 12 : ℚ) ≤ (x : ℚ) / a + (y : ℚ) / b + (z : ℚ) / c) :
    secondFold a b x y c ≤ z := by
  by_contra! hshort
  have hle : z ≤ secondFold a b x y c - 1 := by omega
  unfold shortCheck at hcheck
  have hab : z * (12 * a * b) + (12 * x * b + 12 * y * a) * c < 13 * a * b * c :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hle) _).trans_lt hcheck
  have hQ : (z : ℚ) * (12 * a * b) + (12 * x * b + 12 * y * a) * c < 13 * a * b * c := by
    exact_mod_cast hab
  have haQ : (0 : ℚ) < a := by exact_mod_cast ha
  have hbQ : (0 : ℚ) < b := by exact_mod_cast hb
  have hcQ : (0 : ℚ) < c := by exact_mod_cast hc
  field_simp [haQ.ne', hbQ.ne', hcQ.ne'] at hd
  linarith

private theorem two_folds_le_of_large_tail {a b x y c z : ℕ} (ha : 0 < a)
    (hxa : x < a) (hb : 0 < b) (hc : 45 ≤ c)
    (hcheck : firstError a b x y ≤ (residualShare a b x y - slope a b x y) * 45)
    (hd : (13 / 12 : ℚ) ≤ (x : ℚ) / a + (y : ℚ) / b + (z : ℚ) / c) :
    secondFold a b x y c ≤ z := by
  let qb := (b * (a - x)) ⌈/⌉ a
  let qc := (c * (a - x)) ⌈/⌉ a
  have hqb : 0 < qb := foldPeriod_pos hxa hb
  have haQ : (0 : ℚ) < a := by exact_mod_cast ha
  have hqbQ : (0 : ℚ) < qb := by exact_mod_cast hqb
  have hcQ : (0 : ℚ) < c := by exact_mod_cast (show 0 < c by omega)
  have hc45 : (45 : ℚ) ≤ c := by exact_mod_cast hc
  have he : 0 ≤ firstError a b x y := by unfold firstError; positivity
  have hs : 0 ≤ residualShare a b x y - slope a b x y := by linarith
  have htail : (residualShare a b x y - slope a b x y) * 45 ≤
      (residualShare a b x y - slope a b x y) * (c : ℚ) :=
    mul_le_mul_of_nonneg_left hc45 hs
  have hz : residualShare a b x y * (c : ℚ) ≤ z := by
    apply (le_div_iff₀ hcQ).mp
    unfold residualShare
    linarith
  have hround : (a : ℚ) * qc ≤ (c : ℚ) * ((a - x : ℕ) : ℚ) + ((a - 1 : ℕ) : ℚ) := by
    exact_mod_cast mul_ceilDiv_le_add_pred (c * (a - x)) ha
  have hq : (qc : ℚ) ≤ ((c : ℚ) * ((a - x : ℕ) : ℚ) + ((a - 1 : ℕ) : ℚ)) / a :=
    (le_div_iff₀ haQ).2 (by simpa only [mul_comm (qc : ℚ)] using hround)
  have hmul : (qc : ℚ) * (((qb - y : ℕ) : ℚ) / qb) ≤
      slope a b x y * c + firstError a b x y := by
    calc
      _ ≤ (((c : ℚ) * ((a - x : ℕ) : ℚ) + ((a - 1 : ℕ) : ℚ)) / a) *
          (((qb - y : ℕ) : ℚ) / qb) := mul_le_mul_of_nonneg_right hq (by positivity)
      _ = _ := by unfold slope firstError; ring
  change (qc * (qb - y)) ⌈/⌉ qb ≤ z
  apply (ceilDiv_le_iff_le_mul hqb).2
  have h := hmul.trans (show slope a b x y * c + firstError a b x y ≤ z by linarith)
  have h' : (qc : ℚ) * ((qb - y : ℕ) : ℚ) / qb ≤ z := by
    rwa [mul_div_assoc]
  have h'' := (div_le_iff₀ hqbQ).mp h'
  rw [mul_comm (z : ℚ)] at h''
  exact_mod_cast h''

private theorem cover_exceptional_word {m step bound a b x y c z : ℕ}
    (hm : 0 < m) (hstep : 0 < step) (hdvd : step ∣ m) (hc : 0 < c)
    (word : Fin m → Option (Fin x ⊕ Fin y)) (hole : Fin step)
    (hperiod : ∀ i, Sum.elim (fun _ : Fin x => a) (fun _ : Fin y => b) i ≤ bound)
    (hhole : ∀ r, word r = none ↔ r.val % step = hole.val)
    (hword : ∀ (r : Fin m) (gap : Fin bound) (i : Fin x ⊕ Fin y), 0 < gap.val → word r = some i →
      word ⟨(r.val + gap.val) % m, Nat.mod_lt _ hm⟩ = some i →
      Sum.elim (fun _ : Fin x => a) (fun _ : Fin y => b) i ≤ gap.val)
    (hd : (1 : ℚ) / step ≤ (z : ℚ) / c) :
    Schedulable (Sum.elim (fun _ : Fin x => a)
      (Sum.elim (fun _ : Fin y => b) (fun _ : Fin z => c))) := by
  have hcQ : (0 : ℚ) < c := by exact_mod_cast hc
  have hmQ : (0 : ℚ) < step := by exact_mod_cast hstep
  have hmul : (c : ℚ) ≤ (step : ℚ) * z := by
    have h := (div_le_div_iff₀ hmQ hcQ).mp hd
    rw [one_mul, mul_comm (z : ℚ)] at h
    exact h
  have hf : c ⌈/⌉ step ≤ z := (ceilDiv_le_iff_le_mul hstep).2 (by exact_mod_cast hmul)
  have hfpos : 0 < c ⌈/⌉ step := by
    have := le_smul_ceilDiv (b := c) hstep
    by_contra! h
    have : c ⌈/⌉ step = 0 := by omega
    simp_all
  have h := cover_residue_word hm hstep hdvd word hole _ (fun _ : Fin z => c)
    hperiod hhole hword (cover_team (hfpos.trans_le hf) hf)
  let e := Equiv.sumAssoc (Fin x) (Fin y) (Fin z)
  apply cover_of_selection e _ h e.injective
  intro i
  rcases i with (i | i) | i <;> exact le_rfl

-- The B slots are numbered within each base word and rotate through the B agents
-- across successive blocks. One full labeled cycle therefore uses y base blocks.
private def rotatingWord {m x y : ℕ} [NeZero m] (hy : 0 < y) (count : ℕ)
    (word : Fin m → Option (Fin x ⊕ ℕ)) (r : Fin (m * y)) : Option (Fin x ⊕ Fin y) :=
  (word (Fin.ofNat m r.val)).map fun
    | .inl i => .inl i
    | .inr j => .inr ⟨(r.val / m * count + j) % y, Nat.mod_lt _ hy⟩

private def wordOne : Fin 21 → Option (Fin 1 ⊕ Fin 3) :=
  rotatingWord (m := 7) (y := 3) (by decide) 4
    ![none, some (.inr 0), some (.inl 0), some (.inr 1), some (.inr 2),
      some (.inl 0), some (.inr 3)]

private def wordTwo : Fin 45 → Option (Fin 1 ⊕ Fin 5) :=
  rotatingWord (m := 9) (y := 5) (by decide) 6
    ![none, some (.inr 0), some (.inl 0), some (.inr 1), some (.inr 2), some (.inr 3),
      some (.inl 0), some (.inr 4), some (.inr 5)]

private def wordThree : Fin 40 → Option (Fin 2 ⊕ Fin 4) :=
  rotatingWord (m := 10) (y := 4) (by decide) 5
    ![some (.inr 0), none, some (.inr 1), some (.inl 0), some (.inl 1),
      some (.inr 2), some (.inr 3), some (.inr 4), some (.inl 0), some (.inl 1)]

set_option maxRecDepth 4096 in
private theorem cover_exception {a b x y c z : ℕ} (hc : 0 < c)
    (he : exceptional a b x y)
    (hd : (13 / 12 : ℚ) ≤ (x : ℚ) / a + (y : ℚ) / b + (z : ℚ) / c) :
    Schedulable (Sum.elim (fun _ : Fin x => a)
      (Sum.elim (fun _ : Fin y => b) (fun _ : Fin z => c))) := by
  unfold exceptional at he
  simp only [Prod.mk.injEq] at he
  rcases he with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · apply cover_exceptional_word (m := 21) (step := 7) (bound := 5)
      (by decide) (by decide) (by decide) hc wordOne 0
      (by decide) (by decide) (by decide)
    norm_num at hd ⊢
    linarith
  · apply cover_exceptional_word (m := 45) (step := 9) (bound := 7)
      (by decide) (by decide) (by decide) hc wordTwo 0
      (by decide) (by decide) (by decide)
    norm_num at hd ⊢
    linarith
  · apply cover_exceptional_word (m := 40) (step := 10) (bound := 7)
      (by decide) (by decide) (by decide) hc wordThree 1
      (by decide) (by decide) (by decide)
    norm_num at hd ⊢
    linarith

private theorem cover_three_teams {a b c x y z : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hd : (13 / 12 : ℚ) ≤ (x : ℚ) / a + (y : ℚ) / b + (z : ℚ) / c) :
    Schedulable (Sum.elim (fun _ : Fin x => a)
      (Sum.elim (fun _ : Fin y => b) (fun _ : Fin z => c))) := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  by_cases hxa : x < a
  · by_cases hb12 : 12 ≤ b
    · let p := Sum.elim (fun _ : Fin y => b) (fun _ : Fin z => c)
      let f (n : ℕ) := (n * (a - x)) ⌈/⌉ a
      have hp (i) : b ≤ p i := by
        cases i with
        | inl i => exact le_rfl
        | inr i => exact hbc.le
      have hfold := density_le_folded hx hxa hb p hp
      have hd' : (13 / 12 : ℚ) ≤ density (Sum.elim (fun _ : Fin x => a) p) := by
        rw [density_sum_team]
        dsimp only [p]
        rw [density_sum_team]
        simp only [density, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          div_eq_mul_inv, one_mul] at hd ⊢
        linarith
      have ht : 0 < (((a - x : ℕ) : ℚ) / a + 1 / (b : ℚ)) := by positivity
      have hrec := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 12)
        (show (12 : ℚ) ≤ b by exact_mod_cast hb12)
      apply fold_team hx hxa
      apply cover_of_two_periods (f ∘ p)
      · exact fun i => foldPeriod_pos hxa (hb.trans_le (hp i))
      · have hset : Finset.univ.image (f ∘ p) ⊆ {f b, f c} := by
          rw [Finset.image_subset_iff]
          intro i _
          cases i <;> simp [p]
        exact (Finset.card_le_card hset).trans ((Finset.card_insert_le ..).trans (by simp))
      · by_contra! hlt
        have hmul := mul_lt_mul_of_pos_left hlt ht
        change density (Sum.elim (fun _ : Fin x => a) p) ≤
          1 - ((a - x : ℕ) : ℚ) / a +
            (((a - x : ℕ) : ℚ) / a + 1 / (b : ℚ)) * density (f ∘ p) at hfold
        linarith only [hd', hfold, hmul, hrec]
    · let qb := (b * (a - x)) ⌈/⌉ a
      by_cases hyb : y < qb
      · have hqb : qb ≤ b := (ceilDiv_le_iff_le_mul ha).2 (by
          simpa only [mul_comm a b] using Nat.mul_le_mul_left b (Nat.sub_le a x))
        obtain he | hu | ⟨hlarge, hsmall⟩ := small_prefix_check ⟨b, by omega⟩
          ⟨a, by omega⟩ ⟨x, by omega⟩ ⟨y, by omega⟩
          (show 2 ≤ a by omega) hab hx hxa hy hyb
        · exact cover_exception hc he hd
        · exact cover_by_two_folds hx hy _ (fun _ _ => cover_team hz
            (two_unit_folds_le ha hxa hb hc hu hd))
        · have hfold : secondFold a b x y c ≤ z := by
            by_cases hc45 : 45 ≤ c
            · exact two_folds_le_of_large_tail ha hxa hb hc45 hlarge hd
            · exact two_folds_le_of_short_check ha hb hc (hsmall ⟨c, by omega⟩ hbc) hd
          exact cover_by_two_folds hx hy _ (fun _ _ => cover_team hz hfold)
      · exact cover_by_two_folds hx hy _ (fun _ h => (hyb h).elim)
  · exact cover_of_selection Sum.inl (fun _ => le_rfl) (cover_team hx (by omega))
      Sum.inl_injective

/-- Jalan's upper bound: any finite family of positive periods taking at most three distinct
values and of density at least 13/12 covers all integer slots. -/
theorem three_period_threshold {α : Type*} [Fintype α] (p : α → ℕ)
    (hp : ∀ i, 0 < p i) (hk : (Finset.univ.image p).card ≤ 3)
    (hd : (13 / 12 : ℚ) ≤ density p) : Schedulable p := by
  classical
  by_cases htwo : (Finset.univ.image p).card ≤ 2
  · exact cover_of_two_periods p hp htwo (by linarith)
  obtain ⟨a, x, β, instβ, q, e, ha, hx, hq, hqcard, he, hsum⟩ :=
    exists_minimum_team hp (lt_of_lt_of_le (by norm_num) hd)
  apply cover_of_selection e (fun j => (he j).ge) _ e.injective
  have haQ : (0 : ℚ) < a := by exact_mod_cast ha
  by_cases hxa : x < a
  · have hshare : (x : ℚ) / a < 1 := (div_lt_one haQ).mpr (by exact_mod_cast hxa)
    have hqden : 0 < density q := by linarith
    obtain ⟨b, y, γ, instγ, r, f, hb, hy, hr, hrcard, hf, hsumq⟩ :=
      exists_minimum_team (fun i => ha.trans (hq i)) hqden
    have hab : a < b := by
      have h := hq (f (Sum.inl ⟨0, hy⟩))
      rw [← hf] at h
      exact h
    have hrcard' : (Finset.univ.image r).card = 1 := by omega
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hrcard'
    have hconst (i : γ) : r i = c := Finset.mem_singleton.mp (hc ▸
      Finset.mem_image_of_mem _ (Finset.mem_univ i))
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hc ▸ Finset.mem_singleton_self c)
    have hbc : b < c := hi ▸ hr i
    let z := Fintype.card γ
    have hz : 0 < z := Fintype.card_pos_iff.mpr ⟨i⟩
    let g := (Fintype.equivFin γ).symm
    have hrden : density r = (z : ℚ) / c := by
      simp [density, hconst, z, div_eq_mul_inv]
    have hd' : (13 / 12 : ℚ) ≤ (x : ℚ) / a + (y : ℚ) / b + (z : ℚ) / c := by
      rw [hsum, hsumq, hrden] at hd
      linarith
    refine cover_of_selection (Sum.map id fun j => f (Sum.map id g j)) ?_
      (cover_three_teams ha hab hbc hx hy hz hd') ?_
    · rintro (j | j)
      · exact le_rfl
      · rcases j with j | j
        · exact (hf (Sum.inl j)).ge
        · exact ((hf (Sum.inr (g j))).symm.trans (hconst _)).le
    · exact Sum.map_injective.mpr ⟨Function.injective_id, f.injective.comp
        (Sum.map_injective.mpr ⟨Function.injective_id, g.injective⟩)⟩
  · exact cover_of_selection Sum.inl (fun _ => le_rfl) (cover_team hx (by omega))
      Sum.inl_injective

end D5.S3.Combinatorics.PinwheelCovering
