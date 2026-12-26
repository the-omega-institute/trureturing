/- GID: D5/S3/QuantumContext/OverlapWeightNormalisation
   generality: G
   mirror-B: D5/B/S3/QuantumContext/OverlapWeightNormalisation
   mirror-E: none(waiver:symbolic-proof-only)
   anchors: []
   utility: none
   digest: A weight normalised on every probability tuple of length at least three and bounded on one side of an interval is affine. -/

import D5.S3.Quantum.Foundation.EffectAdditivityStability
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Basic

set_option autoImplicit false

namespace D5.S3.QuantumContext.OverlapWeightNormalisation

open Finset

/-- The weight `G` sums to one over every probability tuple of length `n`. -/
def IsNormalised (n : ℕ) (G : ℝ → ℝ) : Prop :=
  ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) → ∑ i, t i = 1 → ∑ i, G (t i) = 1

/-- `G` is bounded below, or bounded above, on some nonempty open interval inside `[0, 1]`. -/
def OneSidedBoundedSomewhere (G : ℝ → ℝ) : Prop :=
  ∃ α β M : ℝ, 0 ≤ α ∧ α < β ∧ β ≤ 1 ∧
    ((∀ t ∈ Set.Ioo α β, M ≤ G t) ∨ ∀ t ∈ Set.Ioo α β, G t ≤ M)

private theorem value_one {k : ℕ} {G : ℝ → ℝ} (h : IsNormalised (k + 1) G) :
    G 1 + k * G 0 = 1 := by
  have h1 := h (Fin.cons 1 fun _ => 0)
    (fun i => by refine Fin.cases ?_ (fun _ => ?_) i <;> simp) (by simp [Fin.sum_univ_succ])
  simpa [Fin.sum_univ_succ] using h1

/-- Merging two slots of a tuple with at least three slots. -/
private theorem merge_slots {k : ℕ} {G : ℝ → ℝ} (h : IsNormalised (k + 3) G) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ 1) : G s + G t = G (s + t) + G 0 := by
  have key (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = s + t) :
      G a + (G b + (G (1 - (s + t)) + k * G 0)) = 1 := by
    have h1 := h (Fin.cons a (Fin.cons b (Fin.cons (1 - (s + t)) fun _ => 0)))
      (fun i => by
        refine Fin.cases ha (fun i => ?_) i
        refine Fin.cases hb (fun i => ?_) i
        refine Fin.cases ?_ (fun _ => ?_) i
        · change (0 : ℝ) ≤ 1 - (s + t)
          linarith
        · simp)
      (by simp [Fin.sum_univ_succ]; linarith)
    simpa [Fin.sum_univ_succ] using h1
  have h1 := key s t hs ht rfl
  have h2 := key (s + t) 0 (by linarith) le_rfl (add_zero _)
  linarith

section Triangle

variable {B : ℝ → ℝ} (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → s + t ≤ 1 → B (s + t) = B s + B t)
include hadd

private theorem nat_mul (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (hk : k * x ≤ 1) :
    B (k * x) = k * B x := by
  induction k with
  | zero =>
    have := hadd 0 0 le_rfl le_rfl (by norm_num)
    rw [add_zero] at this
    simpa using this
  | succ k ih =>
    have e : ((k + 1 : ℕ) : ℝ) * x = k * x + x := by push_cast; ring
    rw [e] at hk ⊢
    have hkx : 0 ≤ (k : ℝ) * x := by positivity
    rw [hadd _ _ hkx hx hk, ih (by linarith)]
    push_cast
    ring

private theorem rat_eq_zero (h1 : B 1 = 0) {q : ℚ} (h0 : 0 ≤ q) (hq : q ≤ 1) :
    B q = 0 := by
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hu : B (1 / q.den) = 0 := by
    have h := nat_mul hadd q.den (x := 1 / q.den) (by positivity) (by field_simp; exact le_rfl)
    rw [mul_one_div_cancel hd.ne', h1] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hd.ne'
  have hnum : (q : ℝ) = (q.num.toNat : ℕ) * (1 / q.den : ℝ) := by
    have h2 : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr h0)
    have h3 : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by exact_mod_cast h2
    rw [h3, mul_one_div]
    exact Rat.cast_def q
  have hq' : (q : ℝ) ≤ 1 := by exact_mod_cast hq
  rw [hnum] at hq' ⊢
  rw [nat_mul hadd _ (by positivity) hq', hu, mul_zero]

/-- A lower bound on one interval spreads by rational translations to all of `[0, 1]`. -/
private theorem lower_bound_spreads (h1 : B 1 = 0) {α β M : ℝ} (hα : 0 ≤ α) (hαβ : α < β)
    (hβ : β ≤ 1) (hM : ∀ t ∈ Set.Ioo α β, M ≤ B t) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    M ≤ B x := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show α - x < β - x by linarith)
  have hmem : x + q ∈ Set.Ioo α β := ⟨by linarith, by linarith⟩
  have hB := hM _ hmem
  rcases le_total 0 q with hq | hq
  · have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
    have hz := rat_eq_zero hadd h1 hq (by exact_mod_cast (by linarith : (q : ℝ) ≤ 1))
    rwa [hadd x q hx0 hq' (by linarith), hz, add_zero] at hB
  · have hq' : (q : ℝ) ≤ 0 := by exact_mod_cast hq
    have hz := rat_eq_zero hadd h1 (q := -q) (by linarith)
      (by exact_mod_cast (by push_cast; linarith : ((-q : ℚ) : ℝ) ≤ 1))
    have h := hadd (x + q) ((-q : ℚ) : ℝ) (by linarith [hmem.1]) (by push_cast; linarith)
      (by push_cast; linarith)
    rw [hz, add_zero] at h
    rw [← h] at hB
    simpa using hB

private theorem eq_zero_of_lower_bound (h1 : B 1 = 0) {α β M : ℝ} (hα : 0 ≤ α) (hαβ : α < β)
    (hβ : β ≤ 1) (hM : ∀ t ∈ Set.Ioo α β, M ≤ B t) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    B x = 0 := by
  have hlow {y : ℝ} (h0 : 0 ≤ y) (h2 : y ≤ 1) : M ≤ B y :=
    lower_bound_spreads hadd h1 hα hαβ hβ hM h0 h2
  have h := Quantum.Foundation.EffectAdditivityStability.bounded_interval_stability
    B 0 (-M) le_rfl h1 (fun t h0 h2 => by
      have hr := hadd t (1 - t) h0 (by linarith) (by linarith)
      rw [add_sub_cancel, h1] at hr
      exact abs_le.mpr ⟨by linarith [hlow h0 h2],
        by linarith [hlow (sub_nonneg.mpr h2) (by linarith)]⟩)
    (fun s t hs ht hst => by rw [hadd s t hs ht hst]; simp) x hx0 hx1
  simpa using h

private theorem eq_zero_of_one_sided_bound (h1 : B 1 = 0) (hb : OneSidedBoundedSomewhere B)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : B x = 0 := by
  obtain ⟨α, β, M, hα, hαβ, hβ, hM | hM⟩ := hb
  · exact eq_zero_of_lower_bound hadd h1 hα hαβ hβ hM hx0 hx1
  · have h := eq_zero_of_lower_bound (B := fun y => -B y) (M := -M)
      (fun s t hs ht hst => by simp only [hadd s t hs ht hst]; ring) (by simp [h1]) hα hαβ hβ
      (fun t ht => neg_le_neg (hM t ht)) hx0 hx1
    simpa using h

end Triangle

/-- Subtracting an affine function keeps a one-sided bound inside `[0, 1]`. -/
private theorem OneSidedBoundedSomewhere.sub_affine {G : ℝ → ℝ}
    (hb : OneSidedBoundedSomewhere G) (a c : ℝ) :
    OneSidedBoundedSomewhere fun x => G x - (a + c * x) := by
  have hc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : |c * x| ≤ |c| := by
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_of_le_one_right (abs_nonneg c) h1
  obtain ⟨α, β, M, hα, hαβ, hβ, hM | hM⟩ := hb
  · refine ⟨α, β, M - a - |c|, hα, hαβ, hβ, Or.inl fun t ht => ?_⟩
    have := (abs_le.mp (hc (hα.trans ht.1.le) (ht.2.le.trans hβ))).2
    have := hM t ht
    linarith
  · refine ⟨α, β, M - a + |c|, hα, hαβ, hβ, Or.inr fun t ht => ?_⟩
    have := (abs_le.mp (hc (hα.trans ht.1.le) (ht.2.le.trans hβ))).1
    have := hM t ht
    linarith

private theorem affine_of_normalised {n : ℕ} (hn : 3 ≤ n) {G : ℝ → ℝ}
    (hb : OneSidedBoundedSomewhere G) (h : IsNormalised n G) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, G t = G 0 + (1 - n * G 0) * t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 := value_one (k := k + 2) h
  intro t ht
  have hz := eq_zero_of_one_sided_bound
    (B := fun x => G x - (G 0 + (1 - ((k + 3 : ℕ) : ℝ) * G 0) * x))
    (fun s t hs ht hst => by
      have := merge_slots h hs ht hst
      linear_combination -this)
    (by push_cast at h1 ⊢; linear_combination h1) (hb.sub_affine _ _) ht.1 ht.2
  linarith

private theorem normalised_of_affine {n : ℕ} {G : ℝ → ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, G t = G 0 + (1 - n * G 0) * t) : IsNormalised n G := by
  intro t ht hsum
  have hle (i : Fin n) : t i ≤ 1 :=
    hsum ▸ single_le_sum (fun j _ => ht j) (mem_univ i)
  rw [sum_congr rfl fun i _ => h (t i) ⟨ht i, hle i⟩, sum_add_distrib, ← mul_sum, hsum]
  simp

/-- **Normalised overlap weights are affine.** Let `G : ℝ → ℝ`.

* If `G(t) = G(0) + (1 - n G(0)) t` on `[0, 1]`, then `G` sums to one over every probability
  tuple of length `n`, and for `n ≥ 2` it is nonnegative on `[0, 1]` exactly when
  `0 ≤ G(0) ≤ 1 / (n - 1)`.
* Suppose `G` is bounded below, or bounded above, on some nonempty open interval inside
  `[0, 1]`. For `n ≥ 3` the normalisation is equivalent to that affine formula. If `G` is
  normalised for two lengths `1 ≤ n < m` with `m ≥ 3`, then `G(t) = t` on `[0, 1]`. -/
theorem normalised_overlap_weight_affine (G : ℝ → ℝ) :
    (∀ n : ℕ, (∀ t ∈ Set.Icc (0 : ℝ) 1, G t = G 0 + (1 - n * G 0) * t) →
      IsNormalised n G ∧
      (2 ≤ n → ((∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ G t) ↔
        0 ≤ G 0 ∧ G 0 ≤ 1 / ((n : ℝ) - 1)))) ∧
    (OneSidedBoundedSomewhere G →
      (∀ n : ℕ, 3 ≤ n →
        (IsNormalised n G ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, G t = G 0 + (1 - n * G 0) * t)) ∧
      (∀ n m : ℕ, 1 ≤ n → n < m → 3 ≤ m → IsNormalised n G → IsNormalised m G →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, G t = t)) := by
  refine ⟨fun n h => ⟨normalised_of_affine h, fun hn => ?_⟩, fun hb =>
    ⟨fun n hn => ⟨affine_of_normalised hn hb, normalised_of_affine⟩, ?_⟩⟩
  · have hn1 : (0 : ℝ) < n - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h1 := h 1 ⟨zero_le_one, le_rfl⟩
    rw [le_div_iff₀ hn1]
    constructor
    · intro hpos
      have := hpos 1 ⟨zero_le_one, le_rfl⟩
      exact ⟨hpos 0 ⟨le_rfl, zero_le_one⟩, by linarith⟩
    · rintro ⟨h0, hle⟩ t ht
      rw [h t ht]
      have h2 := mul_nonneg h0 (sub_nonneg.mpr ht.2)
      have h3 := mul_nonneg (show 0 ≤ 1 - G 0 * (n - 1) by linarith) ht.1
      linarith
  · intro n m hn hnm hm hN hM t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (hn.trans hnm.le)
    have hkl : (k : ℝ) < l := by exact_mod_cast Nat.lt_of_succ_lt_succ hnm
    have h0 : G 0 = 0 := by
      have e : ((l : ℝ) - k) * G 0 = 0 := by
        linear_combination value_one hM - value_one hN
      exact (mul_eq_zero.mp e).resolve_left (by linarith)
    have h := affine_of_normalised hm hb hM t ht
    simpa [h0] using h

end D5.S3.QuantumContext.OverlapWeightNormalisation
