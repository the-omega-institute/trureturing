/- GID: D5/S3/Combinatorics/PinwheelCovering/FourPeriodUpperBound
   generality: G
   mirror-B: D5/B/S3/Combinatorics/PinwheelCovering/FourPeriodUpperBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Order.Floor.Div]
   utility: none
   digest: The positive-slot density threshold for the four-period case of Jalan's Conjecture 8.1. -/

import D5.S3.Combinatorics.PinwheelCovering.FourPeriodLowerBound
import D5.S3.Combinatorics.PinwheelCovering.FourPeriodUpperCutoff
import D5.S3.Combinatorics.PinwheelCovering.ThreePeriodUpperBound
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Rat.BigOperators

/-! The density threshold for four distinct periods, with a bounded prefix check. -/

namespace D5.S3.Combinatorics.PinwheelCovering

private def fold (a x n : ℕ) : ℕ := (n * (a - x)) ⌈/⌉ a

private def twice (a b x y n : ℕ) : ℕ := fold (fold a x b) y (fold a x n)

-- These three coefficients clear the density denominator 120 * a * b * c * d.
private def densityDen (a b c : ℕ) : ℕ := 120 * a * b * c
private def prefixNum (a b c x y z : ℕ) : ℕ := 120 * (x * b * c + y * a * c + z * a * b)
private def thresholdNum (a b c : ℕ) : ℕ := 139 * a * b * c

-- The affine bound for the argument of the last ceiling has these numerator coefficients.
private def slopeNum (a B C x y z : ℕ) : ℕ := (a - x) * (B - y) * (C - z)
private def errorNum (a B C y z : ℕ) : ℕ := ((a - 1) * (B - y) + a * (B - 1)) * (C - z)

private def affineCheck (a b c x y z k : ℕ) : Prop :=
  let B := fold a x b
  let C := twice a b x y c
  let D := a * B * C
  densityDen a b c * (slopeNum a B C x y z * k + errorNum a B C y z) +
      prefixNum a b c x y z * D * k ≤ thresholdNum a b c * D * k

private def shortCheck (a b c x y z d : ℕ) : Prop :=
  (fold (twice a b x y c) z (twice a b x y d) - 1) * densityDen a b c +
      prefixNum a b c x y z * d < thresholdNum a b c * d

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 1024 in

private theorem small_prefix_check (b : Fin 15) :
    ∀ (a : Fin b.val) (c : Fin 35), 2 ≤ a.val → b.val < c.val →
    ∀ (x : Fin a.val), 0 < x.val →
    ∀ (y : Fin (fold a.val x.val b.val)), 0 < y.val →
    ∀ (z : Fin (twice a.val b.val x.val y.val c.val)), 0 < z.val →
      (a.val, b.val, c.val, x.val, y.val, z.val) = (3, 5, 7, 1, 3, 1) ∨
      (a.val, b.val, c.val, x.val, y.val, z.val) = (2, 3, 5, 1, 1, 1) ∨
      affineCheck a.val b.val c.val x.val y.val z.val (c.val + 1) ∨
      (affineCheck a.val b.val c.val x.val y.val z.val (max 33 (c.val + 1)) ∧
        ∀ d : Fin 33, c.val < d.val → shortCheck a.val b.val c.val x.val y.val z.val d.val) := by
  -- In the cleared test the last multiplicity occurs only in an affine expression.
  have affine_endpoint_check {c z base p q bound : Nat}
      (hz : 1 ≤ z) (hzc : z < c)
      (atLower : base + (p * (c - 1) + q * 1) ≤ bound)
      (atUpper : base + (p * (c - (c - 1)) + q * (c - 1)) ≤ bound) :
      base + (p * (c - z) + q * z) ≤ bound := by
    by_cases hpq : p ≤ q
    · obtain ⟨gap, rfl⟩ := Nat.exists_eq_add_of_le hpq
      have expand (i : Nat) (hi : i ≤ c) :
          p * (c - i) + (p + gap) * i = p * c + gap * i := by
        rw [Nat.add_mul, ← Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hi]
      rw [expand (c - 1) (by omega)] at atUpper
      rw [expand z (by omega)]
      exact Nat.le_trans (Nat.add_le_add_left
        (Nat.add_le_add_left (Nat.mul_le_mul_left gap (by omega)) (p * c)) base) atUpper
    · obtain ⟨gap, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hpq)
      have expand (i : Nat) (hi : i ≤ c) :
          (q + gap) * (c - i) + q * i = q * c + gap * (c - i) := by
        rw [Nat.add_mul, Nat.add_right_comm, ← Nat.mul_add, Nat.sub_add_cancel hi]
      rw [expand 1 (by omega)] at atLower
      rw [expand z (by omega)]
      exact Nat.le_trans (Nat.add_le_add_left
        (Nat.add_le_add_left (Nat.mul_le_mul_left gap (by omega)) (q * c)) base) atLower
  have affine_regroup (a b c B C x y z k : Nat) :
      let A := 120 * a * b * c
      let D := a * B * C
      let s := (a - x) * (B - y)
      let e := (a - 1) * (B - y) + a * (B - 1)
      A * ((s * (C - z)) * k + e * (C - z)) +
          (120 * (x * b * c + y * a * c + z * a * b)) * D * k =
        ((120 * (x * b * c + y * a * c)) * D * k) +
          ((A * (s * k + e)) * (C - z) + (120 * a * b * D * k) * z) := by
    dsimp only
    simp only [Nat.mul_add, Nat.add_mul]
    ac_rfl
  have affineCheck_of_endpoints {a b c x y z k : ℕ}
      (hz : 1 ≤ z) (hzc : z < twice a b x y c)
      (h1 : affineCheck a b c x y 1 k)
      (h2 : affineCheck a b c x y (twice a b x y c - 1) k) :
      affineCheck a b c x y z k := by
    unfold affineCheck at h1 h2 ⊢
    dsimp only [densityDen, slopeNum, errorNum, prefixNum] at h1 h2 ⊢
    rw [affine_regroup] at h1 h2 ⊢
    exact affine_endpoint_check hz hzc h1 h2
  let smallPrefixCheck (a b c x y : ℕ) : Prop :=
    ∀ z : Fin (twice a b x y c), 0 < z.val →
      (a, b, c, x, y, z.val) = (3, 5, 7, 1, 3, 1) ∨
      (a, b, c, x, y, z.val) = (2, 3, 5, 1, 1, 1) ∨
      affineCheck a b c x y z.val (c + 1) ∨
      (affineCheck a b c x y z.val (max 33 (c + 1)) ∧
        ∀ d : Fin 33, c < d.val → shortCheck a b c x y z.val d.val)
  have bounded (b : Fin 15) :
      ∀ (a : Fin b.val) (c : Fin 35), 2 ≤ a.val → b.val < c.val →
      ∀ (x : Fin a.val), 0 < x.val →
      ∀ (y : Fin (fold a.val x.val b.val)), 0 < y.val →
        (affineCheck a.val b.val c.val x.val y.val 1 (c.val + 1) ∧
          affineCheck a.val b.val c.val x.val y.val
            (twice a.val b.val x.val y.val c.val - 1) (c.val + 1)) ∨
        smallPrefixCheck a.val b.val c.val x.val y.val := by
    fin_cases b <;>
      dsimp only [smallPrefixCheck, affineCheck, shortCheck] <;>
      decide +kernel
  intro a c ha hc x hx y hy z hz
  rcases bounded b a c ha hc x hx y hy with ⟨h1, h2⟩ | h
  · exact Or.inr (Or.inr (Or.inl (affineCheck_of_endpoints hz z.isLt h1 h2)))
  · exact h z hz

private theorem cleared_density {a b c d x y z m : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : (139 / 120 : ℚ) ≤ (x : ℚ) / a + (y : ℚ) / b + (z : ℚ) / c + (m : ℚ) / d) :
    thresholdNum a b c * d ≤ densityDen a b c * m + prefixNum a b c x y z * d := by
  have haQ : (0 : ℚ) < a := by exact_mod_cast ha
  have hbQ : (0 : ℚ) < b := by exact_mod_cast hb
  have hcQ : (0 : ℚ) < c := by exact_mod_cast hc
  have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
  field_simp [haQ.ne', hbQ.ne', hcQ.ne', hdQ.ne'] at h
  unfold thresholdNum densityDen prefixNum
  exact_mod_cast (show (139 : ℚ) * a * b * c * d ≤
    120 * a * b * c * m + 120 * (x * (b : ℚ) * c + y * (a : ℚ) * c + z * (a : ℚ) * b) * d by
      linarith only [h])

private theorem affine_le_of_endpoint {s e r k d : ℕ}
    (hk : 0 < k) (hkd : k ≤ d) (h : s * k + e ≤ r * k) : s * d + e ≤ r * d := by
  have hs : s ≤ r := Nat.le_of_mul_le_mul_right ((Nat.le_add_right _ _).trans h) hk
  obtain ⟨gap, hr⟩ := Nat.exists_eq_add_of_le hs
  rw [hr, Nat.add_mul, Nat.add_le_add_iff_left] at h ⊢
  exact h.trans (Nat.mul_le_mul_left gap hkd)

private theorem third_fold_le_of_affine {a b c x y z k d m : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hxa : x < a) (hyB : y < fold a x b)
    (hk : 0 < k) (hkd : k ≤ d)
    (hcheck : affineCheck a b c x y z k)
    (hd : thresholdNum a b c * d ≤ densityDen a b c * m + prefixNum a b c x y z * d) :
    fold (twice a b x y c) z (twice a b x y d) ≤ m := by
  let B := fold a x b
  let C := twice a b x y c
  let D := a * B * C
  let A := densityDen a b c
  let Q := prefixNum a b c x y z
  let N := thresholdNum a b c
  let S := slopeNum a B C x y z
  let E := errorNum a B C y z
  have hB : 0 < B := foldPeriod_pos hxa hb
  have hC : 0 < C := foldPeriod_pos hyB (foldPeriod_pos hxa hc)
  have hD : 0 < D := Nat.mul_pos (Nat.mul_pos ha hB) hC
  have hA : 0 < A := by unfold A densityDen; positivity
  change A * (S * k + E) + Q * D * k ≤ N * D * k at hcheck
  have hendpoint : (A * S + Q * D) * k + A * E ≤ (N * D) * k := by
    calc
      _ = A * (S * k + E) + Q * D * k := by ring
      _ ≤ _ := hcheck
  have h := affine_le_of_endpoint hk hkd hendpoint
  have hscaled : A * (S * d + E) + Q * D * d ≤ (A * (D * m)) + Q * D * d := by
    calc
      _ = (A * S + Q * D) * d + A * E := by ring
      _ ≤ N * D * d := h
      _ = (N * d) * D := by ring
      _ ≤ (A * m + Q * d) * D := Nat.mul_le_mul_right D hd
      _ = _ := by ring
  have hbound : S * d + E ≤ D * m :=
    Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right hscaled) hA
  have hfold :
      fold C z (twice a b x y d) ≤
        (d * (a - x) * (B - y) * (C - z) + (a - 1) * (B - y) * (C - z) +
          a * (B - 1) * (C - z)) ⌈/⌉ D :=
    ceilDiv_three_folds_le (a - x) (B - y) (C - z) ha hB hC d
  apply hfold.trans ((ceilDiv_le_iff_le_mul hD).2 ?_)
  convert hbound using 1
  dsimp only [S, E, slopeNum, errorNum]
  ring

private theorem third_fold_le_of_short {a b c x y z d m : ℕ}
    (hcheck : shortCheck a b c x y z d)
    (hd : thresholdNum a b c * d ≤ densityDen a b c * m + prefixNum a b c x y z * d) :
    fold (twice a b x y c) z (twice a b x y d) ≤ m := by
  by_contra! h
  have hm : m ≤ fold (twice a b x y c) z (twice a b x y d) - 1 := by omega
  unfold shortCheck at hcheck
  rw [Nat.mul_comm (densityDen a b c) m] at hd
  exact (not_lt_of_ge (hd.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) _))) hcheck

private theorem third_fold_le_of_units {d m : ℕ}
    (hd : thresholdNum 2 3 5 * d ≤ densityDen 2 3 5 * m + prefixNum 2 3 5 1 1 1 * d) :
    fold (twice 2 3 1 1 5) 1 (twice 2 3 1 1 d) ≤ m := by
  rw [show twice 2 3 1 1 5 = 2 by decide]
  unfold twice
  rw [show fold 2 1 3 = 2 by decide]
  simp only [fold, show (2 - 1 : ℕ) = 1 by decide, mul_one,
    ceilDiv_le_iff_le_mul (by decide : 0 < (2 : ℕ))]
  norm_num [thresholdNum, densityDen, prefixNum] at hd
  omega

private theorem cover_kernel_teams {d m : ℕ} (hd : 0 < d)
    (h : (139 / 120 : ℚ) ≤ 1 / 3 + 3 / 5 + 1 / 7 + (m : ℚ) / d) :
    Schedulable (Sum.elim (fun _ : Fin 1 => 3)
      (Sum.elim (fun _ : Fin 3 => 5) (Sum.elim (fun _ : Fin 1 => 7) (fun _ : Fin m => d)))) := by
  let f : Fin 5 → Fin 1 ⊕ Fin 3 ⊕ Fin 1 :=
    ![.inl 0, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2), .inr (.inr 0)]
  let g : (Fin 5 ⊕ Fin m) → Fin 1 ⊕ Fin 3 ⊕ Fin 1 ⊕ Fin m :=
    Sum.elim (fun i => Sum.map id (Sum.map id Sum.inl) (f i)) (Sum.inr ∘ Sum.inr ∘ Sum.inr)
  refine cover_of_selection g ?_ (cover_kernel_fourth hd h) ?_
  · rintro (i | i)
    · fin_cases i <;> exact le_rfl
    · exact le_rfl
  · rintro (i | i) (j | j) heq
    · have hf : Function.Injective f := by
        change ∀ i j, f i = f j → i = j
        simp only [f]
        decide +kernel
      exact congrArg Sum.inl
        (hf ((Sum.map_injective.mpr ⟨Function.injective_id, Sum.map_injective.mpr
          ⟨Function.injective_id, Sum.inl_injective⟩⟩) heq))
    · fin_cases i <;> cases heq
    · fin_cases j <;> cases heq
    · simpa [g] using heq

private theorem cover_small_four_teams {a b c d x y z m : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hb14 : b ≤ 14) (hc34 : c ≤ 34)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hm : 0 < m)
    (hd : (139 / 120 : ℚ) ≤ (x : ℚ) / a + (y : ℚ) / b + (z : ℚ) / c + (m : ℚ) / d) :
    Schedulable (Sum.elim (fun _ : Fin x => a)
      (Sum.elim (fun _ : Fin y => b) (Sum.elim (fun _ : Fin z => c) (fun _ : Fin m => d)))) := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hdpos := hc.trans hcd
  by_cases hkernel : (a, b, c, x, y, z) = (3, 5, 7, 1, 3, 1)
  · simp only [Prod.mk.injEq] at hkernel
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hkernel
    exact cover_kernel_teams hdpos hd
  apply cover_by_two_folds hx hy
  intro hxa hyB
  let B := fold a x b
  let C := twice a b x y c
  let q := twice a b x y d
  change Schedulable (fun i : Fin z ⊕ Fin m =>
    twice a b x y (Sum.elim (fun _ : Fin z => c) (fun _ : Fin m => d) i))
  have heq : (fun i : Fin z ⊕ Fin m =>
      twice a b x y (Sum.elim (fun _ : Fin z => c) (fun _ : Fin m => d) i)) =
      Sum.elim (fun _ : Fin z => C) (fun _ : Fin m => q) := by
    funext i
    cases i <;> rfl
  rw [heq]
  by_cases hzC : z < C
  · apply fold_team hz hzC
    apply cover_team hm
    have hd' := cleared_density ha hb hc hdpos hd
    have hcheck := small_prefix_check ⟨b, by omega⟩ ⟨a, hab⟩ ⟨c, by omega⟩
      (show 2 ≤ a by omega) hbc ⟨x, hxa⟩ hx ⟨y, hyB⟩ hy ⟨z, hzC⟩ hz
    have hnext : c + 1 ≤ d := by omega
    rcases hcheck.resolve_left hkernel with hunit | hearly | ⟨hlate, hshort⟩
    · simp only [Prod.mk.injEq] at hunit
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hunit
      exact third_fold_le_of_units hd'
    · exact third_fold_le_of_affine ha hb hc hxa hyB (Nat.succ_pos c) hnext hearly hd'
    · by_cases hd33 : 33 ≤ d
      · exact third_fold_le_of_affine ha hb hc hxa hyB ((Nat.succ_pos c).trans_le (le_max_right _ _))
          (max_le hd33 hnext) hlate hd'
      · exact third_fold_le_of_short (hshort ⟨d, by omega⟩ hcd) hd'
  · exact cover_of_selection Sum.inl (fun _ => le_rfl)
      (cover_team hz (Nat.le_of_not_gt hzC)) Sum.inl_injective

private theorem density_pos_of_image_card_pos {α : Type*} [Fintype α] (p : α → ℕ)
    (hp : ∀ i, 0 < p i) (hcard : 0 < (Finset.univ.image p).card) : 0 < density p := by
  obtain ⟨n, hn⟩ := Finset.card_pos.mp hcard
  obtain ⟨i, _, _⟩ := Finset.mem_image.mp hn
  unfold density
  exact Finset.sum_pos' (fun j _ => by positivity)
    ⟨i, Finset.mem_univ i, one_div_pos.mpr (by exact_mod_cast hp i)⟩

/-- Any finite family of positive integer periods with at most four distinct values
and density at least 139/120 covers all integer slots. -/
theorem four_period_threshold {α : Type*} [Fintype α] (p : α → ℕ)
    (hp : ∀ i, 0 < p i) (hk : (Finset.univ.image p).card ≤ 4)
    (hd : (139 / 120 : ℚ) ≤ density p) : Schedulable p := by
  classical
  by_cases hthree : (Finset.univ.image p).card ≤ 3
  · exact three_period_threshold p hp hthree (by linarith)
  obtain ⟨a, x, β, instβ, q, e, ha, hx, hq, hqcard, he, hsum⟩ :=
    exists_minimum_team hp (lt_of_lt_of_le (by norm_num) hd)
  apply cover_of_selection e (fun j => (he j).ge) _ e.injective
  by_cases hxa : x < a
  swap
  · exact cover_of_selection Sum.inl (fun _ => le_rfl) (cover_team hx (by omega))
      Sum.inl_injective
  have hqpos (i : β) : 0 < q i := ha.trans (hq i)
  obtain ⟨b, y, γ, instγ, r, f, hb, hy, hr, hrcard, hf, hsumq⟩ :=
    exists_minimum_team hqpos (density_pos_of_image_card_pos q hqpos (by omega))
  have hab : a < b := by
    have h := hq (f (Sum.inl ⟨0, hy⟩))
    rwa [← hf] at h
  by_cases hb15 : 15 ≤ b
  · refine cover_of_second_period_ge_fifteen three_period_threshold hx hxa q ?_ (by omega) ?_
    · intro i
      obtain ⟨j, rfl⟩ := f.surjective i
      rw [← hf]
      rcases j with j | j
      · exact hb15
      · exact hb15.trans (hr j).le
    · rwa [density_sum_team, ← hsum]
  refine cover_of_selection
    (p := Sum.elim (fun _ : Fin x => a) (Sum.elim (fun _ : Fin y => b) r))
    (Sum.map id f) ?_ ?_ (Sum.map_injective.mpr ⟨Function.injective_id, f.injective⟩)
  · rintro (j | j)
    · exact le_rfl
    · exact (hf j).ge
  have hrpos (i : γ) : 0 < r i := hb.trans (hr i)
  obtain ⟨c, z, δ, instδ, s, g, hc, hz, hs, hscard, hg, hsumr⟩ :=
    exists_minimum_team hrpos (density_pos_of_image_card_pos r hrpos (by omega))
  have hbc : b < c := by
    have h := hr (g (Sum.inl ⟨0, hz⟩))
    rwa [← hg] at h
  by_cases hc35 : 35 ≤ c
  · refine cover_of_second_period_le_fourteen_of_tail_ge_thirty_five hab (by omega)
      hx hy r ?_ (by omega) ?_
    · intro i
      obtain ⟨j, rfl⟩ := g.surjective i
      rw [← hg]
      rcases j with j | j
      · exact hc35
      · exact hc35.trans (hs j).le
    · rwa [density_sum_team, density_sum_team, ← hsumq, ← hsum]
  have hscard' : (Finset.univ.image s).card = 1 := by omega
  obtain ⟨d, hdval⟩ := Finset.card_eq_one.mp hscard'
  have hconst (i : δ) : s i = d := Finset.mem_singleton.mp (hdval ▸
    Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hdval ▸ Finset.mem_singleton_self d)
  have hcd : c < d := hi ▸ hs i
  let m := Fintype.card δ
  have hm : 0 < m := Fintype.card_pos_iff.mpr ⟨i⟩
  let v := (Fintype.equivFin δ).symm
  have hsden : density s = (m : ℚ) / d := by
    simp [density, hconst, m, div_eq_mul_inv]
  have hd' : (139 / 120 : ℚ) ≤ (x : ℚ) / a + (y : ℚ) / b + (z : ℚ) / c + (m : ℚ) / d := by
    rw [hsum, hsumq, hsumr, hsden] at hd
    linarith only [hd]
  refine cover_of_selection (Sum.map id (Sum.map id fun j => g (Sum.map id v j))) ?_
    (cover_small_four_teams ha hab hbc hcd (by omega) (by omega) hx hy hz hm hd') ?_
  · rintro (j | j)
    · exact le_rfl
    · rcases j with j | j
      · exact le_rfl
      · rcases j with j | j
        · exact (hg (Sum.inl j)).ge
        · exact ((hg (Sum.inr (v j))).symm.trans (hconst _)).le
  · exact Sum.map_injective.mpr ⟨Function.injective_id, Sum.map_injective.mpr
      ⟨Function.injective_id, g.injective.comp (Sum.map_injective.mpr
        ⟨Function.injective_id, v.injective⟩)⟩⟩

/-- The slots in Jalan's model are the integers 1, 2, 3, and so on. -/
abbrev PositiveSlot := {t : ℤ // 1 ≤ t}

/-- Assign one agent to each positive slot with at least its period between repeated uses. -/
def SchedulableOnPositiveSlots {α : Type*} (p : α → ℕ) : Prop :=
  ∃ assign : PositiveSlot → α, ∀ ⦃s t : PositiveSlot⦄, (s : ℤ) < t →
    assign s = assign t → (p (assign s) : ℤ) ≤ (t : ℤ) - s

/-- The real sum of reciprocal periods, counting each labelled agent once. -/
noncomputable def realDensity {α : Type*} [Fintype α] (p : α → ℕ) : ℝ :=
  ∑ i, 1 / (p i : ℝ)

open Filter Topology in
/-- The case `k = 4` of Jalan's Conjecture 8.1 (arXiv:2612.00099v1). -/
theorem jalan_conjecture_eight_one_four_periods :
    IsLeast {cutoff : ℝ | ∀ {α : Type} [Fintype α] (p : α → ℕ),
      (∀ i, 0 < p i) → (Finset.univ.image p).card ≤ 4 →
      cutoff ≤ realDensity p → SchedulableOnPositiveSlots p} (139 / 120) := by
  have cast_density {α : Type} [Fintype α] (p : α → ℕ) :
      (density p : ℝ) = realDensity p := by
    simp [density, realDensity, Rat.cast_sum]
  have cast_cutoff : ((139 / 120 : ℚ) : ℝ) = 139 / 120 := by
    rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]
  constructor
  · intro α inst p hp hk hd
    change (139 / 120 : ℝ) ≤ realDensity p at hd
    rw [← cast_density] at hd
    have hrat : (139 / 120 : ℚ) ≤ density p := Rat.cast_le.mp (cast_cutoff ▸ hd)
    obtain ⟨assign, separated⟩ := four_period_threshold p hp hk hrat
    exact ⟨fun t => assign t, fun {_ _} hst heq => separated hst heq⟩
  · intro cutoff valid
    by_contra! hcutoff
    obtain ⟨q, hq, hqLimit⟩ := exists_rat_btwn hcutoff
    have hqRat : q < (139 / 120 : ℚ) := Rat.cast_lt.mp (cast_cutoff ▸ hqLimit)
    have habove : ∀ᶠ z in atTop, q < fourPeriodDensity z :=
      four_period_density_from_below.2.eventually (eventually_gt_nhds hqRat)
    obtain ⟨z, hzdensity, hz⟩ := (habove.and (eventually_ge_atTop (1 : ℕ))).exists
    have hp : ∀ i, 0 < fourPeriod z i := by
      rintro (i | i)
      · fin_cases i <;> norm_num [fourPeriod]
      · change 0 < 8 * z + 1
        omega
    have hk : (Finset.univ.image (fourPeriod z)).card ≤ 4 := by
      rw [four_period_values hz]
      calc
        _ ≤ ({3, 5, 8 * z + 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({5, 8 * z + 1} : Finset ℕ).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ ≤ ({8 * z + 1} : Finset ℕ).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 4 := by simp
    have hreal : (q : ℝ) < realDensity (fourPeriod z) := by
      rw [← cast_density]
      exact_mod_cast hzdensity
    obtain ⟨assign, separated⟩ := valid (fourPeriod z) hp hk (hq.trans hreal).le
    let extend (t : ℤ) : Fin 3 ⊕ Fin z := if ht : 1 ≤ t then assign ⟨t, ht⟩ else .inl 0
    apply four_period_no_positive_assignment z extend
    intro s t hs hst heq
    have ht : 1 ≤ t := hs.trans hst.le
    have hlabel : assign ⟨s, hs⟩ = assign ⟨t, ht⟩ := by simpa [extend, hs, ht] using heq
    simpa [extend, hs] using separated (s := ⟨s, hs⟩) (t := ⟨t, ht⟩) hst hlabel

end D5.S3.Combinatorics.PinwheelCovering
