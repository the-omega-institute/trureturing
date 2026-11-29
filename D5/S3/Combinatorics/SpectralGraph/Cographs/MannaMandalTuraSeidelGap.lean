/- GID: D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraSeidelGap
   generality: I
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraSeidelGap
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The closed Seidel spectral gap for positive-block C-graphs. -/

import D5.S3.Combinatorics.SpectralGraph.MandalMannaDQDilworthRefutation
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import OmegaBuild.Commands

compile_only_with_mathlib

/-! # The Seidel interval for C-graphs -/

namespace D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraSeidelGap

open MandalMannaDQDilworthRefutation (Vertices reverseCGraph cGraph)
open Matrix
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

/-- The Seidel matrix of a simple graph, with (J) the all-ones matrix. -/
def seidel {V : Type} (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.of (fun _ _ => 1) - 1 - (2 : ℝ) • G.adjMatrix ℝ

private abbrev State := ℝ × ℝ
private abbrev BlockPair := ℕ × ℕ

private def upper (μ : ℝ) (p : ℕ) : ℝ := 2 * p / (μ - 1 + 2 * p)
private def lower (μ : ℝ) (q : ℕ) : ℝ := 2 * q / (μ + 1 - 2 * q)

/-- The two block equations, written before dividing by their coefficients. -/
private def Step (μ : ℝ) (p q : ℕ) (s z : State) : Prop :=
  (μ - 1 + 2 * p) * (s.1 - z.1) = 2 * p * s.2 ∧
  (μ + 1 - 2 * q) * (z.2 - s.2) = 2 * q * z.1

private inductive Transfer (μ : ℝ) : List BlockPair → State → State → Prop
  | nil (s) : Transfer μ [] s s
  | cons {p q ps s m z} : Step μ p q s m → Transfer μ ps m z →
      Transfer μ ((p, q) :: ps) s z

private theorem transfer_append {μ : ℝ} {ps qs : List BlockPair} {s z : State} :
    Transfer μ (ps ++ qs) s z ↔ ∃ m, Transfer μ ps s m ∧ Transfer μ qs m z := by
  induction ps generalizing s with
  | nil =>
    constructor
    · intro h
      exact ⟨s, .nil s, h⟩
    · rintro ⟨m, h, hz⟩
      cases h
      exact hz
  | cons pq ps ih =>
    obtain ⟨p, q⟩ := pq
    constructor
    · intro h
      cases h with
      | cons hs ht =>
        obtain ⟨m, hm, hz⟩ := ih.mp ht
        exact ⟨m, .cons hs hm, hz⟩
    · rintro ⟨m, hm, hz⟩
      cases hm with
      | cons hs ht =>
        exact .cons hs (ih.mpr ⟨m, ht, hz⟩)

private def flip (z : State) : State := (z.2, -z.1)

private theorem step_flip {μ : ℝ} {p q : ℕ} {s z : State} (h : Step μ p q s z) :
    Step (-μ) q p (flip z) (flip s) := by
  rcases h with ⟨hw, hv⟩
  constructor <;> dsimp [flip]
  · linear_combination -hv
  · linear_combination hw

private theorem transfer_flip {μ : ℝ} {ps : List BlockPair} {s z : State}
    (h : Transfer μ ps s z) :
    Transfer (-μ) (ps.reverse.map Prod.swap) (flip z) (flip s) := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih =>
    rw [List.reverse_cons, List.map_append]
    apply transfer_append.mpr
    exact ⟨_, ih, .cons (step_flip hs) (.nil _)⟩

private theorem upper_ne_zero {μ : ℝ} {p : ℕ} (hl : -2 < μ) (_hh : μ < 2)
    (hn : μ ≠ 1) (hm : μ ≠ -1) : μ - 1 + 2 * (p : ℝ) ≠ 0 := by
  rcases p with _ | (_ | p)
  · simpa using sub_ne_zero.mpr hn
  · push_cast
    exact fun h => hm (by linarith)
  · push_cast
    exact fun h => by linarith [Nat.cast_nonneg (α := ℝ) p]

private theorem lower_ne_zero {μ : ℝ} {q : ℕ} (hl : -2 < μ) (hh : μ < 2)
    (hn : μ ≠ 1) (hm : μ ≠ -1) : μ + 1 - 2 * (q : ℝ) ≠ 0 := by
  intro hz
  apply upper_ne_zero (p := q) (μ := -μ) (by linarith) (by linarith)
    (by intro h; exact hm (by linarith)) (by intro h; exact hn (by linarith))
  linarith

private def HasRatio (z : State) (r : ℝ) : Prop :=
  z.2 ≠ 0 ∧ z.1 = r * z.2

private theorem step_ratio {μ : ℝ} {p q : ℕ} {s z : State} {r r' : ℝ}
    (hs : Step μ p q s z) (hr : HasRatio s r)
    (hp : μ - 1 + 2 * (p : ℝ) ≠ 0) (hq : μ + 1 - 2 * (q : ℝ) ≠ 0)
    (hd : 1 + lower μ q * (r - upper μ p) ≠ 0)
    (he : r' * (1 + lower μ q * (r - upper μ p)) = r - upper μ p) :
    HasRatio z r' := by
  have hw : z.1 = (r - upper μ p) * s.2 := by
    have h : s.1 - z.1 = (2 * (p : ℝ) * s.2) / (μ - 1 + 2 * p) :=
      (eq_div_iff hp).2 (by rw [mul_comm]; exact hs.1)
    have h' : s.1 - z.1 = upper μ p * s.2 := by
      simpa only [upper, div_mul_eq_mul_div] using h
    rw [hr.2] at h'
    linear_combination -h'
  have hv : z.2 = (1 + lower μ q * (r - upper μ p)) * s.2 := by
    have h : z.2 - s.2 = (2 * (q : ℝ) * z.1) / (μ + 1 - 2 * q) :=
      (eq_div_iff hq).2 (by rw [mul_comm]; exact hs.2)
    have h' : z.2 - s.2 = lower μ q * z.1 := by
      simpa only [lower, div_mul_eq_mul_div] using h
    rw [hw] at h'
    linear_combination h'
  refine ⟨by rw [hv]; exact mul_ne_zero hd hr.1, ?_⟩
  rw [hw, hv, ← mul_assoc, he]

private theorem below_coefficients {μ : ℝ} {p q : ℕ}
    (hl : 0 ≤ μ) (hh : μ < 1) (hp : 0 < p) (hq : 0 < q) :
    0 < μ - 1 + 2 * (p : ℝ) ∧ μ + 1 - 2 * (q : ℝ) < 0 ∧
    1 < upper μ p ∧ 1 < -lower μ q := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hd : 0 < μ - 1 + 2 * (p : ℝ) := by linarith
  have he : μ + 1 - 2 * (q : ℝ) < 0 := by linarith
  refine ⟨hd, he, (lt_div_iff₀ hd).2 (by linarith), ?_⟩
  rw [lt_neg, lower, div_lt_iff_of_neg he]
  linarith

private theorem step_below {μ : ℝ} {p q : ℕ} {s z : State} {r : ℝ}
    (hl : 0 ≤ μ) (hh : μ < 1) (hp : 0 < p) (hq : 0 < q)
    (hs : Step μ p q s z) (hr : HasRatio s r) (hr₁ : r ≤ 1) :
    ∃ r' ∈ Set.Ioo (-1 : ℝ) 0, HasRatio z r' := by
  obtain ⟨hp', hq', ha, hb⟩ := below_coefficients hl hh hp hq
  let u := upper μ p - r
  let B := -lower μ q
  have hu : 0 < u := by dsimp [u]; linarith
  have hBu : u < B * u := by nlinarith [mul_pos (sub_pos.mpr hb) hu]
  have hd : 0 < 1 + B * u := by linarith
  refine ⟨-u / (1 + B * u), ⟨(lt_div_iff₀ hd).2 (by linarith),
    div_neg_of_neg_of_pos (neg_neg_of_pos hu) hd⟩, ?_⟩
  have he : 1 + lower μ q * (r - upper μ p) = 1 + B * u := by dsimp [B, u]; ring
  apply step_ratio hs hr hp'.ne' hq'.ne <;> rw [he]
  · exact hd.ne'
  · rw [div_mul_cancel₀ _ hd.ne']
    dsimp [u]
    ring

private def Above (t r : ℝ) : Prop :=
  -1 < r ∧ r < t ∧ (r < 0 → r < -(t / (t + 2)))

private theorem above_upper {t : ℝ} {p : ℕ}
    (ht : 0 < t) (hb : t ^ 2 + 2 * t ≤ 1) (hp : 0 < p) :
    0 < t + 2 * (p : ℝ) ∧ 2 * t ≤ upper (t + 1) p ∧
    0 < 1 - upper (t + 1) p ∧ 1 - upper (t + 1) p ≤ t / (t + 2) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hd : 0 < t + 2 * (p : ℝ) := by linarith
  have he : 1 - upper (t + 1) p = t / (t + 2 * (p : ℝ)) := by
    unfold upper
    rw [show t + 1 - 1 + 2 * (p : ℝ) = t + 2 * p by ring]
    field_simp
    ring
  have hm := (div_le_div_iff_of_pos_left ht hd (by linarith : 0 < t + 2)).2
    (show t + 2 ≤ t + 2 * (p : ℝ) by linarith)
  have ha : 2 * t ≤ 2 / (t + 2) := (le_div_iff₀ (by linarith)).2 (by nlinarith)
  have h2 : 2 / (t + 2) = 1 - t / (t + 2) := by
    field_simp
    ring
  refine ⟨hd, ?_, by rw [he]; exact div_pos ht hd, he ▸ hm⟩
  linarith

private theorem above_lower {t : ℝ} {q : ℕ}
    (ht : 0 < t) (hb : t ^ 2 + 2 * t ≤ 1) (hq : 2 ≤ q) :
    t + 2 - 2 * (q : ℝ) < 0 ∧ 1 < -lower (t + 1) q ∧
    -lower (t + 1) q * t < t + 1 := by
  have ht' : t < 1 / 2 := by nlinarith [sq_nonneg t]
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hd : 0 < 2 * (q : ℝ) - t - 2 := by linarith
  have he : -lower (t + 1) q = 2 * q / (2 * (q : ℝ) - t - 2) := by
    unfold lower
    rw [← div_neg]
    ring_nf
  refine ⟨by linarith, by rw [he]; exact (lt_div_iff₀ hd).2 (by linarith), ?_⟩
  have hB : -lower (t + 1) q ≤ 4 / (2 - t) := by
    rw [he, div_le_div_iff₀ hd (by linarith : 0 < 2 - t)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hq') (show 0 ≤ t + 2 by linarith)]
  have hbt := mul_le_mul_of_nonneg_right hB ht.le
  have hbound : 4 / (2 - t) * t < t + 1 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < 2 - t)]
    nlinarith
  exact hbt.trans_lt hbound

private theorem step_above {t : ℝ} {p q : ℕ} {s z : State} {r : ℝ}
    (ht : 0 < t) (hb : t ^ 2 + 2 * t ≤ 1) (hp : 0 < p) (hq : 0 < q)
    (hs : Step (t + 1) p q s z) (hr : HasRatio s r) (hrt : r < t) :
    ∃ r', Above t r' ∧ HasRatio z r' := by
  have ht' : t < 1 / 2 := by nlinarith [sq_nonneg t]
  obtain ⟨hd, ha, _, _⟩ := above_upper ht hb hp
  have hp' : t + 1 - 1 + 2 * (p : ℝ) ≠ 0 := by linarith
  let u := upper (t + 1) p - r
  have hu : t < u := by dsimp [u]; linarith
  by_cases hq₁ : q = 1
  · subst q
    have hb₁ : lower (t + 1) 1 = 2 / t := by norm_num [lower]; ring_nf
    have hq' : t + 1 + 1 - 2 * ((1 : ℕ) : ℝ) ≠ 0 := by push_cast; linarith
    have he : 1 + lower (t + 1) 1 * (r - upper (t + 1) p) = -(2 * u - t) / t := by
      rw [hb₁]
      field_simp
      dsimp [u]
      ring
    have hden : 0 < 2 * u - t := by linarith
    have hpos : 0 < t * u / (2 * u - t) := div_pos (mul_pos ht (ht.trans hu)) hden
    have hlt : t * u / (2 * u - t) < t := (div_lt_iff₀ hden).2 (by
      nlinarith [mul_pos ht (sub_pos.mpr hu)])
    refine ⟨t * u / (2 * u - t), ⟨by linarith, hlt, fun h => False.elim (by linarith)⟩, ?_⟩
    apply step_ratio hs hr hp' hq' <;> rw [he]
    · exact div_ne_zero (neg_ne_zero.mpr hden.ne') ht.ne'
    · rw [show r - upper (t + 1) p = -u by dsimp [u]; ring]
      calc
        t * u / (2 * u - t) * (-(2 * u - t) / t) =
            -(u * ((2 * u - t) / (2 * u - t))) := by
          field_simp [ht.ne', hden.ne']
        _ = -u := by rw [div_self hden.ne', mul_one]
  · obtain ⟨hq', hB, hBt⟩ := above_lower ht hb (show 2 ≤ q by omega)
    let B := -lower (t + 1) q
    have hu' : 0 < u := ht.trans hu
    have hBu : u < B * u := by nlinarith [mul_pos (sub_pos.mpr hB) hu']
    have hden : 0 < 1 + B * u := by linarith
    have hd' : 1 + lower (t + 1) q * (r - upper (t + 1) p) = 1 + B * u := by
      dsimp [B, u]
      ring
    have hpos : 0 < u / (1 + B * u) := div_pos hu' hden
    have hlarge : t / (t + 2) < u / (1 + B * u) := by
      rw [div_lt_div_iff₀ (by linarith : 0 < t + 2) hden]
      have h₁ := mul_lt_mul_of_pos_right hBt hu'
      dsimp [B] at *
      nlinarith
    refine ⟨-u / (1 + B * u), ⟨(lt_div_iff₀ hden).2 (by linarith),
      (div_neg_of_neg_of_pos (neg_neg_of_pos hu') hden).trans ht,
      fun _ => by rw [neg_div]; linarith⟩, ?_⟩
    apply step_ratio hs hr hp' (by linarith) <;> rw [hd']
    · exact hden.ne'
    · rw [div_mul_cancel₀ _ hden.ne']
      dsimp [u]
      ring

private theorem first_above {t : ℝ} {p q : ℕ} {s z : State}
    (ht : 0 < t) (hb : t ^ 2 + 2 * t ≤ 1) (hp : 0 < p) (hq : 0 < q)
    (hs : Step (t + 1) p q s z) (hr : HasRatio s 1) :
    ∃ r, 0 < r ∧ r < t ∧ HasRatio z r := by
  obtain ⟨hd, _, hδ, hδt⟩ := above_upper ht hb hp
  let δ := 1 - upper (t + 1) p
  have hp' : t + 1 - 1 + 2 * (p : ℝ) ≠ 0 := by linarith
  have hδ' : δ * (t + 2) ≤ t := (le_div_iff₀ (by linarith)).1 hδt
  have hδlt : δ < t := by
    nlinarith [mul_pos hδ (show 0 < t + 1 by linarith)]
  let d := 1 + lower (t + 1) q * δ
  have ⟨hq', hden, hlt⟩ : t + 1 + 1 - 2 * (q : ℝ) ≠ 0 ∧ 0 < d ∧ δ < t * d := by
    by_cases hq₁ : q = 1
    · subst q
      have hb₁ : lower (t + 1) 1 = 2 / t := by norm_num [lower]; ring_nf
      have hprod : 0 < lower (t + 1) 1 * δ := by
        rw [hb₁]
        exact mul_pos (div_pos (by norm_num) ht) hδ
      refine ⟨by push_cast; linarith, by dsimp [d]; linarith, ?_⟩
      dsimp [d]
      nlinarith [mul_pos ht hprod]
    · obtain ⟨hq', _, htB⟩ := above_lower ht hb (show 2 ≤ q by omega)
      have hm := mul_lt_mul_of_pos_left htB hδ
      have hlt : δ < t * d := by dsimp [d]; nlinarith
      refine ⟨by linarith, ?_, hlt⟩
      by_contra! hn
      linarith [mul_nonpos_of_nonneg_of_nonpos ht.le hn]
  refine ⟨δ / d, div_pos hδ hden, (div_lt_iff₀ hden).2 hlt, ?_⟩
  exact step_ratio hs hr hp' hq' hden.ne' (div_mul_cancel₀ _ hden.ne')

private theorem leading_ratio {μ : ℝ} {q : ℕ} {s z : State}
    (hμ : 0 ≤ μ) (hu : μ < 2) (hn : μ ≠ 1) (hs : Step μ 0 q s z)
    (hr : HasRatio s 1) : HasRatio z (1 - 2 * q / (μ + 1)) := by
  have hp : μ - 1 + 2 * ((0 : ℕ) : ℝ) ≠ 0 :=
    upper_ne_zero (by linarith) hu hn (by linarith)
  have hq : μ + 1 - 2 * (q : ℝ) ≠ 0 :=
    lower_ne_zero (by linarith) hu hn (by linarith)
  have hμ' : 0 < μ + 1 := by linarith
  have he : (1 - 2 * q / (μ + 1)) * (1 + lower μ q * (1 - upper μ 0)) =
      1 - upper μ 0 := by
    simp only [upper, Nat.cast_zero, mul_zero, zero_div, sub_zero, mul_one, lower]
    field_simp
    ring
  apply step_ratio hs hr hp hq _ he
  intro h
  rw [h, mul_zero] at he
  simp [upper] at he

private theorem trailing_condition {μ : ℝ} {p : ℕ} {s z : State} {r : ℝ}
    (hμ : 0 ≤ μ) (hu : μ < 2) (hn : μ ≠ 1) (hs : Step μ p 0 s z)
    (hr : HasRatio s r) (hz : z.1 + z.2 = 0) :
    r = upper μ p - 1 := by
  have hp : μ - 1 + 2 * (p : ℝ) ≠ 0 :=
    upper_ne_zero (by linarith) hu hn (by linarith)
  have hq : μ + 1 - 2 * ((0 : ℕ) : ℝ) ≠ 0 :=
    lower_ne_zero (by linarith) hu hn (by linarith)
  have h := step_ratio hs hr hp hq (by simp [lower]) (r' := r - upper μ p) (by simp [lower])
  apply (mul_right_cancel₀ h.1)
  linarith [h.2]

private def Full (ps : List BlockPair) : Prop :=
  ∀ pq ∈ ps, 0 < pq.1 ∧ 0 < pq.2

private theorem propagate {μ : ℝ} {ps : List BlockPair} {s z : State} {P : ℝ → Prop}
    (h : Transfer μ ps s z) (hps : Full ps)
    (step : ∀ {p q s z r}, 0 < p → 0 < q → Step μ p q s z → P r →
      HasRatio s r → ∃ r', P r' ∧ HasRatio z r')
    (hstart : ∃ r, P r ∧ HasRatio s r) : ∃ r, P r ∧ HasRatio z r := by
  induction h with
  | nil => exact hstart
  | @cons p q ps s m z hs _ ih =>
    have hpq := hps (p, q) (by simp)
    obtain ⟨r, hr, hs'⟩ := hstart
    exact ih (fun x hx => hps x (List.mem_cons_of_mem _ hx)) (step hpq.1 hpq.2 hs hr hs')

private theorem full_below {μ : ℝ} {pq : BlockPair} {ps : List BlockPair} {s z : State}
    {r : ℝ} (hl : 0 ≤ μ) (hh : μ < 1) (h : Transfer μ (pq :: ps) s z)
    (hps : Full (pq :: ps)) (hr : HasRatio s r) (hr₁ : r ≤ 1) :
    ∃ r', r' ∈ Set.Ioo (-1 : ℝ) 0 ∧ HasRatio z r' := by
  obtain ⟨p, q⟩ := pq
  cases h with
  | cons hs h =>
    have hpq := hps (p, q) (by simp)
    apply propagate h (fun x hx => hps x (List.mem_cons_of_mem _ hx))
    · exact fun hp hq hs hr hratio =>
        step_below hl hh hp hq hs hratio (by have := hr.2; linarith)
    · exact step_below hl hh hpq.1 hpq.2 hs hr hr₁

private theorem full_above {t : ℝ} {pq : BlockPair} {ps : List BlockPair} {s z : State}
    (ht : 0 < t) (hb : t ^ 2 + 2 * t ≤ 1) (h : Transfer (t + 1) (pq :: ps) s z)
    (hps : Full (pq :: ps)) (hr : HasRatio s 1) :
    ∃ r, Above t r ∧ HasRatio z r := by
  obtain ⟨p, q⟩ := pq
  cases h with
  | cons hs h =>
    have hpq := hps (p, q) (by simp)
    obtain ⟨r, hr₀, hrt, hratio⟩ := first_above ht hb hpq.1 hpq.2 hs hr
    apply propagate h (fun x hx => hps x (List.mem_cons_of_mem _ hx))
    · exact fun hp hq hs hr hratio => step_above ht hb hp hq hs hratio hr.2.1
    · exact ⟨r, ⟨by linarith, hrt, fun h => False.elim (by linarith)⟩, hratio⟩

private theorem terminal_ratio {z : State} {r : ℝ} (ht : z.1 + z.2 = 0)
    (hr : HasRatio z r) : r = -1 := by
  apply mul_right_cancel₀ hr.1
  linarith [hr.2]

private theorem positive_full {μ : ℝ} {pq : BlockPair} {ps : List BlockPair} {s z : State}
    (hl : 0 ≤ μ) (hu : μ ≤ Real.sqrt 2) (hn : μ ≠ 1)
    (h : Transfer μ (pq :: ps) s z) (hps : Full (pq :: ps)) (hr : HasRatio s 1) :
    ∃ r, -1 < r ∧ HasRatio z r := by
  by_cases hb : μ < 1
  · obtain ⟨r, hr', hz⟩ := full_below hl hb h hps hr le_rfl
    exact ⟨r, hr'.1, hz⟩
  · let t := μ - 1
    have ht : 0 < t := by dsimp [t]; exact sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt hb) hn.symm)
    have he : μ = t + 1 := by dsimp [t]; ring
    have hsq : t ^ 2 + 2 * t ≤ 1 := by
      dsimp [t]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
        mul_nonneg (sub_nonneg.mpr hu) (add_nonneg hl (Real.sqrt_nonneg 2))]
    rw [he] at h
    obtain ⟨r, hr', hz⟩ := full_above ht hsq h hps hr
    exact ⟨r, hr'.1, hz⟩

private theorem positive_leading {μ : ℝ} {q : ℕ} {ps : List BlockPair} {s z : State}
    (hl : 0 ≤ μ) (hu : μ ≤ Real.sqrt 2) (hn : μ ≠ 1)
    (hq : 0 < q) (hsize : ps = [] → 2 ≤ q) (h : Transfer μ ((0, q) :: ps) s z)
    (hps : Full ps) (hr : HasRatio s 1) (hz : z.1 + z.2 = 0) : False := by
  have hsqrt := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have htwo : μ < 2 := by nlinarith [Real.sqrt_nonneg 2]
  cases h with
  | cons hfirst hrest =>
    have hr' := leading_ratio hl htwo hn hfirst hr
    have hden : 0 < μ + 1 := by linarith
    cases ps with
    | nil =>
      cases hrest
      have hEq := terminal_ratio hz hr'
      have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hsize rfl
      have hval : (2 * (q : ℝ)) / (μ + 1) = 2 := by linarith
      have hnum := (div_eq_iff hden.ne').1 hval
      have hq₂ : q = 2 := by
        by_contra nh
        have hq₀ := hsize rfl
        have hq₃ : (3 : ℝ) ≤ q := by exact_mod_cast (show 3 ≤ q by omega)
        linarith
      subst q
      push_cast at hnum
      exact hn (by linarith)
    | cons pq ps =>
      by_cases hb : μ < 1
      · have hr₁ : 1 - 2 * (q : ℝ) / (μ + 1) ≤ 1 := by
          have hnon := div_nonneg (show 0 ≤ 2 * (q : ℝ) by positivity) hden.le
          linarith
        obtain ⟨r, hrng, hratio⟩ := full_below hl hb hrest hps hr' hr₁
        exact hrng.1.ne (terminal_ratio hz hratio).symm
      · let t := μ - 1
        have ht : 0 < t := sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt hb) hn.symm)
        have he : μ = t + 1 := by dsimp [t]; ring
        have hsq : t ^ 2 + 2 * t ≤ 1 := by
          dsimp [t]
          nlinarith [mul_nonneg (sub_nonneg.mpr hu)
            (add_nonneg hl (Real.sqrt_nonneg 2))]
        have ht' : t < 1 / 2 := by nlinarith [sq_nonneg t]
        have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
        have hd : 0 < t + 2 := by linarith
        have hr₁ : 1 - 2 * (q : ℝ) / (μ + 1) < t := by
          rw [he, show t + 1 + 1 = t + 2 by ring]
          have hh : 1 - t < 2 * (q : ℝ) / (t + 2) := by
            apply (lt_div_iff₀ hd).2
            nlinarith [sq_nonneg t]
          linarith
        obtain ⟨p, q'⟩ := pq
        rw [he] at hrest
        cases hrest with
        | cons hsecond htail =>
          have hpq := hps (p, q') (by simp)
          obtain ⟨r, hrng, hratio⟩ := propagate htail
            (fun x hx => hps x (List.mem_cons_of_mem _ hx))
            (P := Above t)
            (fun hp hq hs hR hrat => step_above ht hsq hp hq hs hrat hR.2.1)
            (step_above ht hsq hpq.1 hpq.2 hsecond hr' hr₁)
          exact hrng.1.ne (terminal_ratio hz hratio).symm

private theorem positive_trailing {μ : ℝ} {p : ℕ} {ps : List BlockPair} {s z : State}
    (hl : 0 ≤ μ) (hu : μ ≤ Real.sqrt 2) (hn : μ ≠ 1)
    (hp : 0 < p) (hsize : ps = [] → 2 ≤ p) (h : Transfer μ (ps ++ [(p, 0)]) s z)
    (hps : Full ps) (hr : HasRatio s 1) (hz : z.1 + z.2 = 0) : False := by
  have hsqrt := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have htwo : μ < 2 := by nlinarith [Real.sqrt_nonneg 2]
  obtain ⟨m, hpre, hlast⟩ := transfer_append.mp h
  cases hlast with
  | cons hlast hnil =>
    cases hnil
    cases ps with
    | nil =>
      cases hpre
      have hb := trailing_condition hl htwo hn hlast hr hz
      have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hsize rfl
      have hd : 0 < μ - 1 + 2 * (p : ℝ) := by linarith
      have he : upper μ p = 2 := by linarith
      have hval := (div_eq_iff hd.ne').1 he
      linarith
    | cons pq ps =>
      by_cases hb : μ < 1
      · obtain ⟨r, hrng, hratio⟩ := full_below hl hb hpre hps hr le_rfl
        obtain ⟨_, _, hcoeff, _⟩ := below_coefficients hl hb hp (q := 1) (by omega)
        have he := trailing_condition hl htwo hn hlast hratio hz
        linarith [hrng.2]
      · let t := μ - 1
        have ht : 0 < t := sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt hb) hn.symm)
        have he : μ = t + 1 := by dsimp [t]; ring
        have hsq : t ^ 2 + 2 * t ≤ 1 := by
          dsimp [t]
          nlinarith [mul_nonneg (sub_nonneg.mpr hu)
            (add_nonneg hl (Real.sqrt_nonneg 2))]
        rw [he] at hpre
        obtain ⟨r, hrng, hratio⟩ := full_above ht hsq hpre hps hr
        obtain ⟨_, _, hδ, hδt⟩ := above_upper ht hsq hp
        have he' := trailing_condition hl htwo hn hlast hratio hz
        rw [he] at he'
        have hrneg : r < 0 := by linarith
        linarith [hrng.2.2 hrneg]

private theorem sum_vertices_cons {a : ℕ} {rs : List ℕ} (x : Vertices (a :: rs) → ℝ) :
    ∑ u, x u = (∑ u : Vertices rs, x (.inl u)) + ∑ u : Fin a, x (.inr u) := by
  exact Fintype.sum_sum_type x

private theorem seidel_entry {V : Type} (G : SimpleGraph V) (u v : V) :
    seidel G u v = if u = v then 0 else if G.Adj u v then -1 else 1 := by
  classical
  by_cases he : u = v
  · subst v
    simp [seidel, SimpleGraph.adjMatrix_apply]
  · by_cases ha : G.Adj u v <;>
      norm_num [seidel, Matrix.one_apply, SimpleGraph.adjMatrix_apply, he, ha]

private theorem entry_cons_left (q : ℕ) (rs : List ℕ) (u v : Vertices rs) :
    seidel (reverseCGraph (q :: rs)) (.inl u) (.inl v) =
      -seidel (reverseCGraph rs) u v := by
  classical
  rw [seidel_entry, seidel_entry]
  by_cases h : u = v
  · subst v
    simp
  · have hn : (Sum.inl u : Vertices (q :: rs)) ≠ Sum.inl v := by
      intro h'
      apply h
      exact Sum.inl.inj h'
    by_cases ha : (reverseCGraph rs).Adj u v <;>
      simp [reverseCGraph, SimpleGraph.compl_adj, SimpleGraph.sum_adj, h, hn, ha]

private theorem entry_cons_lr (q : ℕ) (rs : List ℕ) (u : Vertices rs) (v : Fin q) :
    seidel (reverseCGraph (q :: rs)) (.inl u) (.inr v) = -1 := by
  classical
  rw [seidel_entry]
  simp [reverseCGraph, SimpleGraph.compl_adj, SimpleGraph.sum_adj]

private theorem entry_cons_rl (q : ℕ) (rs : List ℕ) (u : Fin q) (v : Vertices rs) :
    seidel (reverseCGraph (q :: rs)) (.inr u) (.inl v) = -1 := by
  classical
  rw [seidel_entry]
  simp [reverseCGraph, SimpleGraph.compl_adj, SimpleGraph.sum_adj]

private theorem entry_cons_rr (q : ℕ) (rs : List ℕ) (u v : Fin q) :
    seidel (reverseCGraph (q :: rs)) (.inr u) (.inr v) = if u = v then 0 else 1 := by
  classical
  rw [seidel_entry]
  by_cases h : u = v
  · subst v
    simp
  · have hn : (Sum.inr u : Vertices (q :: rs)) ≠ Sum.inr v := by
      intro h'
      apply h
      exact Sum.inr.inj h'
    simp [reverseCGraph, SimpleGraph.compl_adj, SimpleGraph.sum_adj,
      SimpleGraph.top_adj, h, hn]

private abbrev Row (rs : List ℕ) (x : Vertices rs → ℝ) :=
  seidel (reverseCGraph rs) *ᵥ x

private theorem row_inl (q : ℕ) (rs : List ℕ) (x : Vertices (q :: rs) → ℝ)
    (u : Vertices rs) :
    Row (q :: rs) x (.inl u) = -Row rs (fun v => x (.inl v)) u - ∑ v : Fin q, x (.inr v) := by
  simp only [Row, Matrix.mulVec, dotProduct]
  rw [sum_vertices_cons]
  simp only [entry_cons_left, entry_cons_lr, neg_mul, Finset.sum_neg_distrib, one_mul, sub_eq_add_neg]

private theorem row_inr (q : ℕ) (rs : List ℕ) (x : Vertices (q :: rs) → ℝ)
    (u : Fin q) :
    Row (q :: rs) x (.inr u) =
      -(∑ v : Vertices rs, x (.inl v)) + (∑ v : Fin q, x (.inr v)) - x (.inr u) := by
  simp only [Row, Matrix.mulVec, dotProduct]
  rw [sum_vertices_cons]
  simp only [entry_cons_rl, entry_cons_rr, neg_mul, one_mul, Finset.sum_neg_distrib]
  have h (v : Fin q) :
      (if u = v then (0 : ℝ) else 1) * x (.inr v) =
        x (.inr v) - if u = v then x (.inr v) else 0 := by
    split <;> simp
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

private def blockTotals : (rs : List ℕ) → (Vertices rs → ℝ) → State
  | [], _ => (0, 0)
  | [q], x => (0, ∑ u : Fin q, x (.inr u))
  | q :: p :: rs, x =>
      let xy := blockTotals rs (fun u => x (.inl (.inl u)))
      (xy.1 + ∑ u : Fin p, x (.inl (.inr u)), xy.2 + ∑ u : Fin q, x (.inr u))

private theorem sum_blockTotals : ∀ (rs : List ℕ) (x : Vertices rs → ℝ),
    ∑ u, x u = (blockTotals rs x).1 + (blockTotals rs x).2
  | [], x => by
    have : IsEmpty (Vertices []) := inferInstanceAs (IsEmpty PEmpty)
    simp [blockTotals]
  | [q], x => by
    have : IsEmpty (Vertices []) := inferInstanceAs (IsEmpty PEmpty)
    simp [sum_vertices_cons, blockTotals]
  | q :: p :: rs, x => by
    rw [sum_vertices_cons, sum_vertices_cons, sum_blockTotals rs]
    simp only [blockTotals]
    ring

private def pairs : List ℕ → List BlockPair
  | [] => []
  | [q] => [(0, q)]
  | q :: p :: rs => pairs rs ++ [(p, q)]

private def AtEnd (W : ℝ) (xy : State) : State := (W - 2 * xy.1, W + 2 * xy.2)

private theorem step_zero {μ : ℝ} {p q : ℕ} {z : State}
    (hp : μ - 1 + 2 * (p : ℝ) ≠ 0) (hq : μ + 1 - 2 * (q : ℝ) ≠ 0)
    (h : Step μ p q (0, 0) z) : z = (0, 0) := by
  have hw : z.1 = 0 := by
    have hh := h.1
    simp only [mul_zero] at hh
    rw [mul_eq_zero] at hh
    linarith [hh.resolve_left hp]
  have hv : z.2 = 0 := by
    have hh := h.2
    simp only [hw, mul_zero, sub_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left hq
  exact Prod.ext hw hv

private theorem transfer_zero {μ : ℝ} {ps : List BlockPair} {z : State}
    (hl : -2 < μ) (hu : μ < 2) (h₁ : μ ≠ 1) (h₂ : μ ≠ -1)
    (h : Transfer μ ps (0, 0) z) : z = (0, 0) := by
  suffices aux : ∀ {ps : List BlockPair} {s z : State},
      Transfer μ ps s z → s = (0, 0) → z = (0, 0) from
    aux h rfl
  intro ps' s z' h'
  induction h' with
  | nil => exact id
  | cons hs _ ih =>
    intro he
    rw [he] at hs
    exact ih (step_zero (upper_ne_zero hl hu h₁ h₂) (lower_ne_zero hl hu h₁ h₂) hs)

private theorem rows_to_transfer
    {μ : ℝ} (hl : -2 < μ) (hu : μ < 2) (h₁ : μ ≠ 1) (h₂ : μ ≠ -1) :
    ∀ (rs : List ℕ) (x : Vertices rs → ℝ) (C : ℝ),
      (∀ u, Row rs x u + C = μ * x u) →
      let xy := blockTotals rs x
      let W := xy.1 - xy.2 + C
      Transfer μ (pairs rs) (W, W) (AtEnd W xy) ∧ (W = 0 → x = 0)
  | [], x, C, _ => by
    simp only [blockTotals, sub_zero, zero_add, pairs, AtEnd, mul_zero, add_zero]
    refine ⟨.nil _, fun _ => ?_⟩
    funext u
    exact nomatch u
  | [q], x, C, hx => by
    have hEmpty : IsEmpty (Vertices []) := inferInstanceAs (IsEmpty PEmpty)
    let Q := ∑ v : Fin q, x (.inr v)
    let W := -Q + C
    have hv (u : Fin q) : (μ + 1) * x (.inr u) = W + 2 * Q := by
      specialize hx (.inr u)
      rw [row_inr] at hx
      simp only [Finset.univ_eq_empty, Finset.sum_empty, neg_zero, zero_add] at hx
      dsimp [W, Q]
      linear_combination -hx
    have hsum : (μ + 1) * Q = (q : ℝ) * (W + 2 * Q) := by
      change _ * (∑ v : Fin q, x (.inr v)) = _
      rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun i _ => hv i)]
      simp
      ring
    have hstep : Step μ 0 q (W, W) (W, W + 2 * Q) := by
      constructor <;> dsimp
      · ring
      · linear_combination 2 * hsum
    simp only [blockTotals, zero_sub, pairs, AtEnd, mul_zero, sub_zero]
    change Transfer μ [(0, q)] (W, W) (W, W + 2 * Q) ∧ (W = 0 → x = 0)
    refine ⟨.cons hstep (.nil _), fun hW => ?_⟩
    have hQ : Q = 0 := by
      have he : (μ + 1 - 2 * (q : ℝ)) * Q = 0 := by
        rw [hW] at hsum
        linear_combination hsum
      exact (mul_eq_zero.mp he).resolve_left (lower_ne_zero hl hu h₁ h₂)
    funext u
    cases u with
    | inl u => exact nomatch u
    | inr u =>
      have hv' := hv u
      rw [hW, hQ] at hv'
      simp only [mul_zero, add_zero] at hv'
      exact (mul_eq_zero.mp hv').resolve_left (by intro h; exact h₂ (by linarith))
  | q :: p :: rs, x, C, hx => by
    let y : Vertices rs → ℝ := fun u => x (.inl (.inl u))
    let P := ∑ u : Fin p, x (.inl (.inr u))
    let Q := ∑ u : Fin q, x (.inr u)
    let xy := blockTotals rs y
    let W := (xy.1 + P) - (xy.2 + Q) + C
    have hW : xy.1 - xy.2 + (C + P - Q) = W := by dsimp [W]; ring
    have hy (u : Vertices rs) : Row rs y u + (C + P - Q) = μ * y u := by
      have h := hx (.inl (.inl u))
      rw [row_inl, row_inl] at h
      dsimp only [y, P, Q]
      linear_combination h
    have hP (u : Fin p) : (μ - 1) * x (.inl (.inr u)) = W + 2 * xy.2 - 2 * P := by
      have h := hx (.inl (.inr u))
      rw [row_inl, row_inr, sum_blockTotals rs y] at h
      dsimp only [W, P, Q, xy, y]
      linear_combination -h
    have hQ (u : Fin q) : (μ + 1) * x (.inr u) = W - 2 * (xy.1 + P) + 2 * Q := by
      have h := hx (.inr u)
      rw [row_inr, sum_vertices_cons, sum_blockTotals rs y] at h
      dsimp only [W, P, Q, xy, y]
      linear_combination -h
    have hPsum : (μ - 1) * P = (p : ℝ) * (W + 2 * xy.2 - 2 * P) := by
      change _ * (∑ v : Fin p, x (.inl (.inr v))) = _
      rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun i _ => hP i)]
      simp
      ring
    have hQsum : (μ + 1) * Q = (q : ℝ) * (W - 2 * (xy.1 + P) + 2 * Q) := by
      change _ * (∑ v : Fin q, x (.inr v)) = _
      rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun i _ => hQ i)]
      simp
      ring
    have hstep : Step μ p q (AtEnd W xy) (AtEnd W (xy.1 + P, xy.2 + Q)) := by
      constructor <;> dsimp only [AtEnd]
      · linear_combination 2 * hPsum
      · linear_combination 2 * hQsum
    have hprev := rows_to_transfer hl hu h₁ h₂ rs y (C + P - Q) hy
    change Transfer μ (pairs rs) (xy.1 - xy.2 + (C + P - Q), _) _ ∧ _ at hprev
    rw [hW] at hprev
    change Transfer μ (pairs rs ++ [(p, q)]) (W, W) _ ∧ _
    refine ⟨transfer_append.mpr ⟨_, hprev.1, .cons hstep (.nil _)⟩, fun hw => ?_⟩
    change W = 0 at hw
    have hm : AtEnd W xy = (0, 0) := by
      rw [hw]
      have h := hprev.1
      rw [hw] at h
      exact transfer_zero hl hu h₁ h₂ h
    have hz : AtEnd W (xy.1 + P, xy.2 + Q) = (0, 0) := by
      rw [hm] at hstep
      exact step_zero (upper_ne_zero hl hu h₁ h₂) (lower_ne_zero hl hu h₁ h₂) hstep
    have hm₁ := congrArg Prod.fst hm
    have hm₂ := congrArg Prod.snd hm
    have hz₁ := congrArg Prod.fst hz
    have hz₂ := congrArg Prod.snd hz
    dsimp only [AtEnd] at hm₁ hm₂ hz₁ hz₂
    have hP₀ : P = 0 := by linarith
    have hQ₀ : Q = 0 := by linarith
    have hy₀ := hprev.2 hw
    funext u
    change x u = 0
    cases u with
    | inl u =>
      cases u with
      | inl u => exact congrFun hy₀ u
      | inr u =>
        have he := hP u
        rw [hw, hP₀] at he
        have hh : (μ - 1) * x (.inl (.inr u)) = 0 := by linarith
        exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr h₁)
    | inr u =>
      have he := hQ u
      rw [hw, hP₀, hQ₀] at he
      have hh : (μ + 1) * x (.inr u) = 0 := by linarith
      exact (mul_eq_zero.mp hh).resolve_left (by intro h; exact h₂ (by linarith))

private theorem full_append {ps qs : List BlockPair} (hp : Full ps) (hq : Full qs) :
    Full (ps ++ qs) := by
  intro pq h
  exact (List.mem_append.mp h).elim (hp pq) (hq pq)

private theorem full_flip {ps : List BlockPair} (h : Full ps) :
    Full (ps.reverse.map Prod.swap) := by
  intro pq hmem
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem
  have := h x (List.mem_reverse.mp hx)
  exact ⟨this.2, this.1⟩

private theorem pairs_shape : ∀ (rs : List ℕ), (∀ a ∈ rs, 0 < a) →
    (pairs rs = [] ∧ rs = []) ∨ (Full (pairs rs) ∧ pairs rs ≠ []) ∨
    ∃ q ps, pairs rs = (0, q) :: ps ∧ 0 < q ∧ Full ps ∧ (ps = [] → rs = [q])
  | [], _ => Or.inl ⟨rfl, rfl⟩
  | [q], hp => Or.inr (Or.inr ⟨q, [], rfl, hp q (by simp), by simp [Full], fun _ => rfl⟩)
  | q :: p :: rs, hp => by
    have hq := hp q (by simp)
    have hp' := hp p (by simp)
    have hpair : Full [(p, q)] := by simpa [Full] using And.intro hp' hq
    rcases pairs_shape rs (fun a ha => hp a (by simp [ha])) with
      ⟨h, _⟩ | ⟨h, _⟩ | ⟨b, ps, hps, hb, hfull, _⟩
    · exact Or.inr (Or.inl ⟨by simpa [pairs, h] using hpair, by simp [pairs]⟩)
    · exact Or.inr (Or.inl ⟨full_append h hpair, by simp [pairs]⟩)
    · exact Or.inr (Or.inr ⟨b, ps ++ [(p, q)], by simp [pairs, hps], hb,
        full_append hfull hpair, by simp⟩)

private theorem exclude_positive {μ W : ℝ} {rs : List ℕ} {z : State}
    (hμ : 0 ≤ μ) (hu : μ ≤ Real.sqrt 2) (h₁ : μ ≠ 1)
    (hp : ∀ a ∈ rs, 0 < a) (hn : 2 ≤ rs.sum)
    (h : Transfer μ (pairs rs) (W, W) z) (hW : W ≠ 0) (hz : z.1 + z.2 = 0) : False := by
  have hr : HasRatio (W, W) 1 := ⟨hW, by simp⟩
  rcases pairs_shape rs hp with ⟨_, rfl⟩ | ⟨hf, hne⟩ | ⟨q, ps, he, hq, hf, hsize⟩
  · simp at hn
  · cases hh : pairs rs with
    | nil => exact hne hh
    | cons pq ps =>
      rw [hh] at h hf
      obtain ⟨r, hrng, hratio⟩ := positive_full hμ hu h₁ h hf hr
      exact hrng.ne (terminal_ratio hz hratio).symm
  · rw [he] at h
    exact positive_leading hμ hu h₁ hq (fun e => by simpa [hsize e] using hn) h hf hr hz

private theorem exclude_negative {μ W : ℝ} {rs : List ℕ} {z : State}
    (hμ : μ < 0) (hl : -Real.sqrt 2 ≤ μ) (h₁ : μ ≠ -1)
    (hp : ∀ a ∈ rs, 0 < a) (hn : 2 ≤ rs.sum)
    (h : Transfer μ (pairs rs) (W, W) z) (hW : W ≠ 0) (hz : z.1 + z.2 = 0) : False := by
  have hpos : 0 ≤ -μ := by linarith
  have hu : -μ ≤ Real.sqrt 2 := by linarith
  have hx : -μ ≠ 1 := fun he => h₁ (by linarith)
  have htwo : -μ < 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hnz : z.2 ≠ 0 := by
    intro he
    have hz' : flip z = (0, 0) := by
      apply Prod.ext
      · exact he
      · dsimp [flip]; linarith
    have ht := transfer_flip h
    rw [hz'] at ht
    have ht' := transfer_zero (by linarith) htwo hx (by linarith) ht
    exact hW (congrArg Prod.fst ht')
  have hr : HasRatio (flip z) 1 := ⟨by
    change -z.1 ≠ 0
    intro he
    exact hnz (by linarith), by dsimp [flip]; linarith⟩
  have ht := transfer_flip h
  have hend : (flip (W, W)).1 + (flip (W, W)).2 = 0 := by simp [flip]
  rcases pairs_shape rs hp with ⟨_, rfl⟩ | ⟨hf, hne⟩ | ⟨q, ps, he, hq, hf, hsize⟩
  · simp at hn
  · have hfull := full_flip hf
    cases hh : (pairs rs).reverse.map Prod.swap with
    | nil =>
      have he : pairs rs = [] := by simpa using hh
      exact hne he
    | cons pq ps =>
      rw [hh] at ht hfull
      obtain ⟨r, hrng, hratio⟩ := positive_full hpos hu hx ht hfull hr
      exact hrng.ne (terminal_ratio hend hratio).symm
  · rw [he, List.reverse_cons, List.map_append] at ht
    change Transfer (-μ) (ps.reverse.map Prod.swap ++ [(q, 0)]) _ _ at ht
    exact positive_trailing hpos hu hx hq
      (fun e => by
        have he' : ps = [] := by simpa using e
        simpa [hsize he'] using hn) ht (full_flip hf) hr hend

/-- The Seidel spectrum of a positive-block C-graph on at least two vertices
meets the closed interval `[-√2, √2]` only at the possible values `-1` and `1`. -/
theorem result (α : List ℕ) (hα : ∀ a ∈ α, 0 < a) (hn : 2 ≤ α.sum) :
    spectrum ℝ (seidel (cGraph α)) ∩ Set.Icc (-Real.sqrt 2) (Real.sqrt 2) ⊆
      ({-1, 1} : Set ℝ) := by
  classical
  intro μ hμ
  obtain ⟨hμ, hlow, hhigh⟩ := hμ
  by_contra hh
  have hneg : μ ≠ -1 := fun h => hh (by simp [h])
  have hpos : μ ≠ 1 := fun h => hh (by simp [h])
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have htwo : Real.sqrt 2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  rw [← Matrix.spectrum_toLin'] at hμ
  obtain ⟨x, hx⟩ := (Module.End.HasEigenvalue.of_mem_spectrum hμ).exists_hasEigenvector
  have hrow : ∀ u, Row α.reverse x u + 0 = μ * x u := by
    intro u
    simpa [Matrix.toLin'_apply, cGraph] using congrFun hx.apply_eq_smul u
  obtain ⟨ht, hW⟩ := rows_to_transfer (by linarith) (by linarith) hpos hneg α.reverse x 0 hrow
  let xy := blockTotals α.reverse x
  let W := xy.1 - xy.2
  have hne : W ≠ 0 := fun h => (Module.End.hasEigenvector_iff.mp hx).2
    (hW (by simpa [W, xy] using h))
  have htrans : Transfer μ (pairs α.reverse) (W, W) (AtEnd W xy) := by
    simpa [W, xy] using ht
  have hend : (AtEnd W xy).1 + (AtEnd W xy).2 = 0 := by dsimp [AtEnd, W]; ring
  have hp : ∀ a ∈ α.reverse, 0 < a := by simpa using hα
  have hsum : 2 ≤ α.reverse.sum := by simpa using hn
  by_cases hnonneg : 0 ≤ μ
  · exact exclude_positive hnonneg hhigh hpos hp hsum htrans hne hend
  · exact exclude_negative (lt_of_not_ge hnonneg) hlow hneg hp hsum htrans hne hend

private theorem blockTotals_zero : ∀ rs : List ℕ, blockTotals rs (0 : Vertices rs → ℝ) = (0, 0)
  | [] => rfl
  | [_] => by simp [blockTotals]
  | _ :: _ :: rs => by
    simp only [blockTotals, Pi.zero_apply, Finset.sum_const_zero, add_zero]
    exact blockTotals_zero rs

/-- Replace each singleton block pair by its two determined coordinates. -/
private theorem singleton_rows {μ W : ℝ} :
    ∀ (k : ℕ) {z : State}, Transfer μ (List.replicate k ((1, 1) : BlockPair)) (W, W) z →
      ∃ x : Vertices (List.replicate (2 * k) 1) → ℝ,
        (∀ u, Row _ x u + (z.1 + z.2) / 2 = μ * x u) ∧
        z = AtEnd W (blockTotals _ x) ∧ (W ≠ 0 → 0 < k → x ≠ 0)
  | 0, z, h => by
    cases h
    refine ⟨0, (fun u => nomatch u), ?_, by omega⟩
    simp [AtEnd, blockTotals]
  | k + 1, z, h => by
    rw [List.replicate_add] at h
    obtain ⟨m, hpre, hpost⟩ := transfer_append.mp h
    cases hpost with
    | cons hstep hnil =>
      cases hnil
      obtain ⟨x, hx, hm, _⟩ := singleton_rows k hpre
      let P := (m.1 - z.1) / 2
      let Q := (z.2 - m.2) / 2
      let a := List.replicate (2 * k) 1
      let y : Vertices (1 :: 1 :: a) → ℝ :=
        Sum.elim (Sum.elim x (fun _ => P)) (fun _ => Q)
      have hlist : List.replicate (2 * (k + 1)) 1 = 1 :: 1 :: a := by
        rw [show 2 * (k + 1) = 2 + 2 * k by omega, List.replicate_add]
        rfl
      rw [hlist]
      refine ⟨y, ?_, ?_, ?_⟩
      · intro u
        have hw := hstep.1
        have hv := hstep.2
        push_cast at hw hv
        have hsum := sum_blockTotals a x
        have hm₁ := congrArg Prod.fst hm
        have hm₂ := congrArg Prod.snd hm
        dsimp only [AtEnd] at hm₁ hm₂
        cases u with
        | inl u =>
          cases u with
          | inl u =>
            rw [row_inl, row_inl]
            have he := hx u
            simp [y, P, Q] at *
            linarith
          | inr u =>
            rw [row_inl, row_inr]
            simp [y, P, Q, hsum]
            nlinarith
        | inr u =>
          rw [row_inr, sum_vertices_cons]
          simp [y, P, Q, hsum]
          nlinarith
      · apply Prod.ext
        · have he := congrArg Prod.fst hm
          simp [y, AtEnd, blockTotals, P] at ⊢ he
          linarith
        · have he := congrArg Prod.snd hm
          simp [y, AtEnd, blockTotals, Q] at ⊢ he
          linarith
      · intro hW _ hzero
        have hy₀ : P = 0 := congrFun hzero (.inl (.inr 0))
        have hzero' : x = 0 := by
          funext u
          exact congrFun hzero (.inl (.inl u))
        rw [hzero', blockTotals_zero] at hm
        have he : m = (W, W) := by simpa [AtEnd] using hm
        have h := hstep.1
        dsimp [P] at hy₀
        rw [he] at h hy₀
        push_cast at h
        have hd : W - z.1 = 0 := by linarith [show (W - z.1) / 2 = 0 from hy₀]
        rw [hd, mul_zero] at h
        exact hW (by linarith)

private def singletonNext (μ : ℝ) (s : State) : State :=
  let w := s.1 - upper μ 1 * s.2
  (w, s.2 + lower μ 1 * w)

private theorem singleton_step {μ : ℝ} (h₁ : μ ≠ 1) (h₂ : μ ≠ -1) (s : State) :
    Step μ 1 1 s (singletonNext μ s) := by
  have h₁' : μ - 1 ≠ 0 := sub_ne_zero.mpr h₁
  have h₂' : μ + 1 ≠ 0 := by intro h; exact h₂ (by linarith)
  constructor <;> norm_num [singletonNext, upper, lower]
  · rw [show μ - 1 + 2 = μ + 1 by ring]
    field_simp [h₂']
  · rw [show μ + 1 - 2 = μ - 1 by ring, show μ - 1 + 2 = μ + 1 by ring]
    field_simp [h₁', h₂']

private def orbit (μ : ℝ) (s : State) : ℕ → State
  | 0 => s
  | k + 1 => singletonNext μ (orbit μ s k)

private theorem orbit_transfer {μ : ℝ} (h₁ : μ ≠ 1) (h₂ : μ ≠ -1)
    (s : State) (k : ℕ) :
    Transfer μ (List.replicate k ((1, 1) : BlockPair)) s (orbit μ s k) := by
  induction k with
  | zero => exact .nil _
  | succ k ih =>
    rw [List.replicate_add]
    exact transfer_append.mpr ⟨_, ih, .cons (singleton_step h₁ h₂ _) (.nil _)⟩

private abbrev stateSum (s : State) : ℝ := s.1 + s.2

private theorem singleton_sum_recur (μ : ℝ) (s : State) :
    stateSum (singletonNext μ (singletonNext μ s)) =
      (2 - upper μ 1 * lower μ 1) * stateSum (singletonNext μ s) - stateSum s := by
  dsimp [singletonNext]
  ring

private theorem singleton_sum_first {μ : ℝ} (h₁ : μ ≠ 1) (h₂ : μ ≠ -1) :
    stateSum (singletonNext μ (1, 1)) = 2 := by
  have h₁' : μ - 1 ≠ 0 := sub_ne_zero.mpr h₁
  have h₂' : μ + 1 ≠ 0 := by intro h; exact h₂ (by linarith)
  norm_num [singletonNext, upper, lower]
  rw [show μ - 1 + 2 = μ + 1 by ring, show μ + 1 - 2 = μ - 1 by ring]
  field_simp [h₁', h₂']
  ring

private theorem orbit_cos {μ θ : ℝ} (h₁ : μ ≠ 1) (h₂ : μ ≠ -1)
    (hcos : 2 - upper μ 1 * lower μ 1 = 2 * Real.cos θ) (hd : Real.cos (θ / 2) ≠ 0) :
    ∀ k : ℕ, stateSum (orbit μ (1, 1) k) =
      2 * Real.cos (((k : ℝ) - 1 / 2) * θ) / Real.cos (θ / 2)
  | 0 => by
    norm_num [orbit]
    rw [show (1 / 2) * θ = θ / 2 by ring]
    field_simp
  | 1 => by
    simp only [orbit, singleton_sum_first h₁ h₂, Nat.cast_one]
    rw [show (1 - 1 / 2) * θ = θ / 2 by ring]
    field_simp
  | k + 2 => by
    change stateSum (singletonNext μ (singletonNext μ (orbit μ (1, 1) k))) = _
    rw [singleton_sum_recur, hcos]
    change 2 * Real.cos θ * stateSum (orbit μ (1, 1) (k+1)) -
      stateSum (orbit μ (1, 1) k) = _
    rw [orbit_cos h₁ h₂ hcos hd (k+1), orbit_cos h₁ h₂ hcos hd k]
    push_cast
    let x := ((k : ℝ) + 1 - 1 / 2) * θ
    rw [show ((k : ℝ) - 1 / 2) * θ = x - θ by dsimp [x]; ring,
      show ((k : ℝ) + 2 - 1 / 2) * θ = x + θ by dsimp [x]; ring]
    rw [Real.cos_add, Real.cos_sub]
    ring

private def theta (k : ℕ) : ℝ := Real.pi / (2 * (k : ℝ) + 3)

private def edgeValue (k : ℕ) : ℝ :=
  Real.sqrt (1 + (Real.cos (theta k) ^ 2)⁻¹)

private theorem theta_bounds (k : ℕ) : 0 < theta k ∧ theta k < Real.pi / 2 := by
  have h : (0 : ℝ) ≤ k := by positivity
  have hden : 0 < 2 * (k : ℝ) + 3 := by positivity
  refine ⟨div_pos Real.pi_pos hden, (div_lt_iff₀ hden).2 ?_⟩
  have hp := mul_nonneg h Real.pi_pos.le
  nlinarith [Real.pi_pos]

private theorem edgeValue_gt (k : ℕ) : Real.sqrt 2 < edgeValue k := by
  obtain ⟨hθ, hθ'⟩ := theta_bounds k
  have hc := Real.cos_pos_of_mem_Ioo (x := theta k) ⟨by linarith [Real.pi_pos], hθ'⟩
  have hc' : Real.cos (theta k) < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (le_refl 0)
      (by linarith [Real.pi_pos] : theta k ≤ Real.pi) hθ
  have hcs : Real.cos (theta k) ^ 2 < 1 := by nlinarith [sq_nonneg (Real.cos (theta k) - 1)]
  have hsq : 0 < Real.cos (theta k) ^ 2 := by positivity
  have hi : 1 < (Real.cos (theta k) ^ 2)⁻¹ := by
    rw [← one_div]
    exact (lt_div_iff₀ hsq).2 (by linarith)
  exact Real.sqrt_lt_sqrt (by norm_num) (show 2 < 1 + (Real.cos (theta k) ^ 2)⁻¹ by linarith)

private theorem edgeValue_terminal (k : ℕ) :
    stateSum (orbit (edgeValue k) (1, 1) (k + 2)) = 0 := by
  let μ := edgeValue k
  let θ := theta k
  have hμ : 1 < μ := Real.one_lt_sqrt_two.trans (edgeValue_gt k)
  obtain ⟨hθ, hθ'⟩ := theta_bounds k
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ'⟩
  have hsq : μ ^ 2 - 1 = (Real.cos θ ^ 2)⁻¹ := by
    dsimp [μ, edgeValue, θ]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have ht : 2 - upper μ 1 * lower μ 1 = 2 * Real.cos (Real.pi - 2 * θ) := by
    have h₁ : μ + 1 ≠ 0 := by linarith
    have h₂ : μ - 1 ≠ 0 := by linarith
    have hprod : (μ + 1) * (μ - 1) = (Real.cos θ ^ 2)⁻¹ := by
      linear_combination hsq
    norm_num [upper, lower]
    rw [show μ - 1 + 2 = μ + 1 by ring, show μ + 1 - 2 = μ - 1 by ring,
      div_mul_div_comm, hprod, div_inv_eq_mul, Real.cos_two_mul]
    ring
  have hd : Real.cos ((Real.pi - 2 * θ) / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩).ne'
  rw [orbit_cos hμ.ne' (by linarith) ht hd]
  have hden : 2 * (k : ℝ) + 3 ≠ 0 := by positivity
  have he : (2 * (k : ℝ) + 3) * θ = Real.pi := by
    dsimp [θ, theta]
    field_simp
  have hangle : (((k + 2 : ℕ) : ℝ) - 1 / 2) * (Real.pi - 2 * θ) =
      Real.pi / 2 + k * Real.pi := by
    push_cast
    linear_combination -he
  rw [hangle, Real.cos_add_nat_mul_pi]
  simp

private theorem singleton_spectrum_of_transfer {μ W : ℝ} {k : ℕ} {s : State}
    (hk : 0 < k) (hW : W ≠ 0) (hs : s.1 + s.2 = 0)
    (ht : Transfer μ (List.replicate k ((1, 1) : BlockPair)) (W, W) s) :
    μ ∈ spectrum ℝ (seidel (cGraph (List.replicate (2 * k) 1))) := by
  obtain ⟨x, hx, _, hxne⟩ := singleton_rows k ht
  unfold cGraph
  have hrev : (List.replicate (2 * k) 1).reverse = List.replicate (2 * k) 1 :=
    List.reverse_replicate
  generalize (List.replicate (2 * k) 1).reverse = rs at hrev ⊢
  subst rs
  rw [← Matrix.spectrum_toLin']
  refine Module.End.hasEigenvalue_iff_mem_spectrum.mp
    (Module.End.hasEigenvalue_of_hasEigenvector (x := x) ?_)
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  refine ⟨?_, hxne hW hk⟩
  funext u
  simpa [hs, Row] using hx u

private theorem edgeValue_in_spectra (k : ℕ) :
    let C := cGraph (List.replicate (2 * (k + 2)) 1)
    edgeValue k ∈ spectrum ℝ (seidel C) ∧ -edgeValue k ∈ spectrum ℝ (seidel C) := by
  let μ := edgeValue k
  let z := orbit μ (1, 1) (k + 2)
  have hμ : 1 < μ := Real.one_lt_sqrt_two.trans (edgeValue_gt k)
  have hs : z.1 + z.2 = 0 := edgeValue_terminal k
  have ht := orbit_transfer (μ := μ) hμ.ne' (by linarith) (1, 1) (k + 2)
  refine ⟨singleton_spectrum_of_transfer (by omega) one_ne_zero hs ht, ?_⟩
  have hrev := transfer_flip ht
  simp only [List.reverse_replicate, List.map_replicate, Prod.swap] at hrev
  have hstart : flip z = (z.2, z.2) := Prod.ext rfl (by dsimp [flip]; linarith)
  rw [hstart] at hrev
  have hz : z.2 ≠ 0 := by
    intro hz
    have hzz : z = (0, 0) := Prod.ext (by linarith) hz
    have hzero {ν : ℝ} {a b : State} (hν₁ : ν ≠ 1) (hν₂ : ν ≠ -1)
        {n : ℕ} (h : Transfer ν (List.replicate n ((1, 1) : BlockPair)) a b)
        (ha : a = (0, 0)) : b = (0, 0) := by
      induction n generalizing a b with
      | zero => cases h; exact ha
      | succ n ih =>
        rw [List.replicate_succ] at h
        cases h with
        | cons h₁ h₂ =>
          apply ih h₂
          rw [ha] at h₁
          apply step_zero (z := _) (p := 1) (q := 1) _ _ h₁ <;> push_cast <;>
            intro e
          · exact hν₂ (by linarith)
          · exact hν₁ (by linarith)
    have hz' := hzero (ν := -μ) (by linarith) (by linarith) hrev (by simp [hz])
    exact one_ne_zero (congrArg Prod.fst hz')
  exact singleton_spectrum_of_transfer (by omega) hz (by simp [flip]) hrev

private theorem edgeValue_limit :
    Filter.Tendsto edgeValue Filter.atTop (nhds (Real.sqrt 2)) := by
  have hinv := (tendsto_mul_add_inv_atTop_nhds_zero 2 3 (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hθ : Filter.Tendsto theta Filter.atTop (nhds 0) := by
    change Filter.Tendsto (fun k : ℕ => Real.pi / (2 * (k : ℝ) + 3)) _ _
    simpa [div_eq_mul_inv, Function.comp_def] using hinv.const_mul Real.pi
  have hc : Filter.Tendsto (fun k => Real.cos (theta k) ^ 2) Filter.atTop (nhds 1) := by
    simpa using (Real.continuous_cos.continuousAt.tendsto.comp hθ).pow 2
  have hi : Filter.Tendsto (fun k => 1 + (Real.cos (theta k) ^ 2)⁻¹)
      Filter.atTop (nhds 2) := by
    convert (hc.inv₀ (by norm_num)).const_add (1 : ℝ) using 1
    norm_num
  exact hi.sqrt

/-- Both endpoints are optimal, witnessed on the even all-singleton C-graphs. -/
theorem sharp (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ μ : ℝ, Real.sqrt 2 < μ ∧ μ < Real.sqrt 2 + ε ∧
      μ ∈ spectrum ℝ (seidel (cGraph (List.replicate (2 * k) 1))) ∧
      -μ ∈ spectrum ℝ (seidel (cGraph (List.replicate (2 * k) 1))) := by
  have he := edgeValue_limit.eventually (gt_mem_nhds (show Real.sqrt 2 < Real.sqrt 2 + ε by linarith))
  obtain ⟨k, hk⟩ := he.exists
  exact ⟨k + 2, by omega, edgeValue k, edgeValue_gt k, hk, edgeValue_in_spectra k⟩

end

end D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraSeidelGap
