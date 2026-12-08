/- GID: D5/S3/StatisticalMechanics/CellularAutomata/FuksJinRule56528
   generality: I
   mirror-B: D5/B/S3/StatisticalMechanics/CellularAutomata/FuksJinRule56528
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The Rule 56528 local-structure map has a contracting Bernoulli basin. -/

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The Bernoulli basin of the Rule 56528 local-structure recurrence. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter
open scoped Topology

namespace D5.S3.StatisticalMechanics.CellularAutomata.FuksJinRule56528

abbrev Blocks := ℝ × ℝ × ℝ

def divisor01 (p : ℝ) (b : Blocks) : ℝ := 1 - p - b.1

def divisor11 (p : ℝ) (b : Blocks) : ℝ := b.1 - 1 + 2 * p

/-- Each overlapping Bayesian quotient uses the zero rule of Eq. (18). -/
def bayes (num den : ℝ) : ℝ := if den = 0 then 0 else num / den

def term0010 (p : ℝ) (b : Blocks) : ℝ :=
  bayes ((b.1 - b.2.1) * b.2.2) (divisor01 p b)

def term0100 (p : ℝ) (b : Blocks) : ℝ :=
  bayes (b.2.2 * (b.1 - b.2.1)) (divisor01 p b)

def term00110 (p : ℝ) (b : Blocks) : ℝ :=
  let w := 1 - p - b.1 - b.2.2
  bayes ((b.1 - b.2.1) * w * w) (divisor01 p b * divisor11 p b)

def term001100 (p : ℝ) (b : Blocks) : ℝ :=
  let w := 1 - p - b.1 - b.2.2
  bayes ((b.1 - b.2.1) * w * w * (b.1 - b.2.1))
    (divisor01 p b * divisor11 p b * divisor01 p b)

/-- Eq. (17) with its four Bayesian extension terms and its exact constant. -/
def eq17 (p : ℝ) (b : Blocks) : Blocks :=
  let c := p * (1 - p)^4
  (b.1 - c + term0010 p b, b.2.1 - c + term0010 p b,
    2 * c - term0100 p b + b.2.2 - term0010 p b + term00110 p b - term001100 p b)

/-- The rational expression in Eq. (19), used where both divisors are positive. -/
def eq19 (p : ℝ) (b : Blocks) : Blocks :=
  let (x, y, z) := b
  let q := 1 - p
  (x - p * q^4 + (x - y) * z / (q - x),
   y - p * q^4 + (x - y) * z / (q - x),
   2 * p * q^4 - 2 * (x - y) * z / (q - x) + z +
     (x - y) * (q - x - z)^2 / ((q - x) * (x - 1 + 2 * p)) -
     (x - y)^2 * (q - x - z)^2 / ((q - x)^2 * (x - 1 + 2 * p)))

def initial (p : ℝ) : Blocks := ((1 - p)^2, (1 - p)^3, p * (1 - p)^2)

def target (p : ℝ) : Blocks :=
  (1 - p - p * (1 - p)^2, 1 - p - 2 * p * (1 - p)^2, p * (1 - p)^4)

def orbit (p : ℝ) : ℕ → Blocks
  | 0 => initial p
  | n + 1 => eq17 p (orbit p n)

def r (p : ℝ) : ℝ := (1 - p)^2

def cap (p : ℝ) : ℝ := 2 * (1 - p) / (1 + (1 - p))

def eta (p : ℝ) : ℝ := r p ^ 4 * (1 - cap p) / cap p ^ 3

def initialEnergy (p : ℝ) : ℝ := p^2 * (1 - p) * (2 + (1 - p))

def energy (p a w : ℝ) : ℝ := (1 - r p) * (a - r p) + (w - r p * (1 - a))

def Triangle (p a w : ℝ) : Prop :=
  0 ≤ a - r p ∧ 0 ≤ w - r p * (1 - a) ∧ energy p a w ≤ initialEnergy p

def coordinates (p : ℝ) (b : Blocks) : ℝ × ℝ :=
  (divisor01 p b / p, (divisor01 p b - b.2.2) / p)

private def encode (p a w : ℝ) : Blocks :=
  (1 - p - p * a, 1 - p - p * a - p * r p, p * (a - w))

private def drift (p a w : ℝ) : ℝ := r p * (w / a - (1 - r p))

private def loss (p a w : ℝ) : ℝ := r p * (a - r p) * (w / a)^2 / (1 - a)

private def step (p : ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  (s.1 + drift p s.1 s.2, s.2 - drift p s.1 s.2 - loss p s.1 s.2)

private theorem positive_parameters {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    0 < r p ∧ r p < 1 ∧ 0 < cap p ∧ cap p < 1 := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hq1 : 1 - p < 1 := by linarith
  have hden : 0 < 1 + (1 - p) := by linarith
  refine ⟨by unfold r; positivity, ?_, by unfold cap; positivity, ?_⟩
  · exact (pow_lt_one_iff_of_nonneg hq.le (by decide : 2 ≠ 0)).2 hq1
  · unfold cap
    apply (div_lt_iff₀ hden).2
    linarith

private theorem triangle_geometry {p a w : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (h : Triangle p a w) :
    r p ≤ a ∧ a ≤ cap p ∧ r p * (1 - a) ≤ w ∧ w ≤ 1 - a := by
  obtain ⟨_, hr1, _, _⟩ := positive_parameters hp hp1
  obtain ⟨hu, hd, he⟩ := h
  have hbound : initialEnergy p + (2 * r p - r p ^ 2) = 1 - p^2 := by
    unfold initialEnergy r
    ring
  have hcap : r p + (1 - r p) * cap p = 1 - p^2 := by
    have hd : 0 < 1 + (1 - p) := by linarith
    unfold cap r
    field_simp [hd.ne']
    ring
  have hf : energy p a w + (2 * r p - r p ^ 2) = a + w := by
    unfold energy
    ring
  have hs : a + w ≤ 1 - p^2 := by linarith
  refine ⟨by linarith, ?_, by linarith, by nlinarith [sq_nonneg p]⟩
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hr1)
  nlinarith only [hs, hd, hcap]

private theorem eq17_eq19 {p : ℝ} {b : Blocks}
    (h01 : 0 < divisor01 p b) (h11 : 0 < divisor11 p b) :
    eq17 p b = eq19 p b := by
  rcases b with ⟨x, y, z⟩
  have hquot (num den : ℝ) (h : den ≠ 0) : bayes num den = num / den := by
    unfold bayes
    exact ite_eq_right h
  unfold eq17 eq19 term0010 term0100 term00110 term001100
  simp only [hquot _ _ h01.ne', hquot _ _ (mul_pos h01 h11).ne',
    hquot _ _ (mul_pos (mul_pos h01 h11) h01).ne']
  simp only [divisor01, divisor11, Prod.mk.injEq]
  refine ⟨True.intro, True.intro, ?_⟩
  rw [show (1 - p - x) * (x - 1 + 2 * p) * (1 - p - x) =
      (1 - p - x)^2 * (x - 1 + 2 * p) by ring]
  ring

private theorem coordinates_encode {p : ℝ} (hp : p ≠ 0) (a w : ℝ) :
    coordinates p (encode p a w) = (a, w) := by
  unfold coordinates divisor01 encode
  simp only [Prod.mk.injEq]
  constructor <;> field_simp [hp] <;> ring

private theorem encode_coordinates {p : ℝ} {b : Blocks} (hp : p ≠ 0)
    (hplane : b.1 - b.2.1 = p * r p) :
    encode p (coordinates p b).1 (coordinates p b).2 = b := by
  rcases b with ⟨x, y, z⟩
  simp only [coordinates, divisor01, encode, Prod.mk.injEq] at *
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hp] <;> nlinarith only [hplane]

private theorem step_eq19 {p a w : ℝ} (hp : p ≠ 0) (ha : a ≠ 0) (ha1 : 1 - a ≠ 0) :
    eq19 p (encode p a w) = encode p (step p (a, w)).1 (step p (a, w)).2 := by
  simp only [eq19, encode, step, drift, loss, Prod.mk.injEq]
  rw [show 1 - p - (1 - p - p * a) = p * a by ring,
    show 1 - p - p * a - 1 + 2 * p = p * (1 - a) by ring,
    show 1 - p - p * a - (1 - p - p * a - p * r p) = p * r p by ring]
  refine ⟨?_, ?_, ?_⟩ <;> unfold r <;> field_simp [hp, ha, ha1] <;> ring

private theorem drift_eq {p a w : ℝ} (ha : a ≠ 0) :
    drift p a w = r p / a * ((w - r p * (1 - a)) - (a - r p)) := by
  unfold drift
  field_simp [ha]
  ring

private theorem step_u {p a w : ℝ} (ha : a ≠ 0) :
    (step p (a, w)).1 - r p =
      ((a - r p)^2 + r p * (w - r p * (1 - a))) / a := by
  change a + drift p a w - r p = _
  rw [drift_eq ha]
  field_simp [ha]
  ring

private theorem step_energy (p a w : ℝ) :
    energy p (step p (a, w)).1 (step p (a, w)).2 = energy p a w - loss p a w := by
  simp only [step, energy]
  ring

private theorem step_triangle {p a w : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (h : Triangle p a w) : Triangle p (step p (a, w)).1 (step p (a, w)).2 := by
  obtain ⟨hr, _, _, hM1⟩ := positive_parameters hp hp1
  obtain ⟨hra, haM, hrw, hw1⟩ := triangle_geometry hp hp1 h
  obtain ⟨hu, hd, he⟩ := h
  have ha : 0 < a := hr.trans_le hra
  have ha1 : 0 < 1 - a := sub_pos.mpr (haM.trans_lt hM1)
  have hw : 0 ≤ w := (mul_nonneg hr.le ha1.le).trans hrw
  have hratio : 0 ≤ w / a := div_nonneg hw ha.le
  have hloss : 0 ≤ loss p a w := by unfold loss; positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [step_u ha.ne']
    positivity
  · have hquot : (w / a)^2 / (1 - a) ≤ (w / a) / a := by
      apply (div_le_iff₀ ha1).2
      calc
        (w / a)^2 = (w / a / a) * w := by field_simp [ha.ne']
        _ ≤ (w / a / a) * (1 - a) :=
          mul_le_mul_of_nonneg_left hw1 (by positivity)
    have hlower : loss p a w ≤ r p * (a - r p) * (w / a / a) := by
      unfold loss
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hquot (by positivity)
    have hidentity :
        w - r p * (1 - a) - (1 - r p) * drift p a w -
          r p * (a - r p) * (w / a / a) =
        ((1 - r p / a)^2 + r p ^ 2 / a) * (w - r p * (1 - a)) +
          r p * (a - r p)^2 / a^2 := by
      unfold drift
      field_simp [ha.ne']
      ring
    calc
      0 ≤ ((1 - r p / a)^2 + r p ^ 2 / a) * (w - r p * (1 - a)) +
          r p * (a - r p)^2 / a^2 := by positivity
      _ ≤ (step p (a, w)).2 - r p * (1 - (step p (a, w)).1) := by
        rw [← hidentity]
        simp only [step]
        linarith only [hlower]
  · rw [step_energy]
    linarith

private theorem loss_lower {p a w : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (h : Triangle p a w) :
    r p ^ 3 * (1 - cap p) / cap p ^ 2 * (a - r p) ≤ loss p a w := by
  obtain ⟨hr, _, hM, hM1⟩ := positive_parameters hp hp1
  obtain ⟨hra, haM, hrw, _⟩ := triangle_geometry hp hp1 h
  have ha : 0 < a := hr.trans_le hra
  have ha1 : 0 < 1 - a := sub_pos.mpr (haM.trans_lt hM1)
  have hu : 0 ≤ a - r p := sub_nonneg.mpr hra
  have hw : 0 ≤ w := (mul_nonneg hr.le ha1.le).trans hrw
  have hw2 : (r p * (1 - a))^2 ≤ w^2 := by gcongr
  calc
    _ ≤ r p ^ 3 * (1 - a) / a^2 * (a - r p) := by
      gcongr
    _ = r p * (a - r p) * (r p * (1 - a))^2 / a^2 / (1 - a) := by
      field_simp [ha.ne', ha1.ne']
    _ ≤ loss p a w := by
      unfold loss
      rw [div_pow, mul_div_assoc (r p * (a - r p))]
      gcongr

private theorem step_u_lower {p a w : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (h : Triangle p a w) :
    r p / cap p * (w - r p * (1 - a)) ≤ (step p (a, w)).1 - r p := by
  obtain ⟨hr, _, hM, _⟩ := positive_parameters hp hp1
  obtain ⟨hra, haM, _, _⟩ := triangle_geometry hp hp1 h
  have ha : 0 < a := hr.trans_le hra
  have hd := h.2.1
  rw [step_u ha.ne']
  calc
    _ = (r p * (w - r p * (1 - a))) / cap p := by ring
    _ ≤ (r p * (w - r p * (1 - a))) / a := by gcongr
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (sq_nonneg _)

private theorem eta_mem {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    0 < eta p ∧ eta p < 1 := by
  obtain ⟨hr, hr1, hM, hM1⟩ := positive_parameters hp hp1
  have hrM : r p ≤ cap p := by
    have hq : 0 < 1 - p := sub_pos.mpr hp1
    have hq1 : 1 - p < 1 := by linarith
    unfold r cap
    apply (le_div_iff₀ (by linarith : 0 < 1 + (1 - p))).2
    have h : (1 - p)^2 * (1 + (1 - p)) ≤ (1 - p) * 2 := by
      calc
        _ ≤ (1 - p) * (1 + (1 - p)) := by
          gcongr
          nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hq1.le)]
        _ ≤ _ := by gcongr; linarith
    linarith
  constructor
  · unfold eta
    positivity
  · calc
      eta p = (r p / cap p)^3 * r p * (1 - cap p) := by
        unfold eta
        field_simp [hM.ne']
      _ ≤ 1 * 1 * (1 - cap p) := by
        gcongr
        exact pow_le_one₀ (by positivity) ((div_le_one hM).2 hrM)
      _ < 1 := by linarith

private theorem contraction {p a w : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (h : Triangle p a w) :
    let s := step p (a, w)
    let t := step p s
    energy p t.1 t.2 ≤ (1 - eta p) * energy p a w := by
  let s := step p (a, w)
  change energy p (step p s).1 (step p s).2 ≤ _
  have hs : Triangle p s.1 s.2 := step_triangle hp hp1 h
  obtain ⟨hr, hr1, hM, hM1⟩ := positive_parameters hp hp1
  obtain ⟨hra, haM, _, _⟩ := triangle_geometry hp hp1 h
  let c := r p ^ 3 * (1 - cap p) / cap p ^ 2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hratio : r p / cap p ≤ 1 := (div_le_one hM).2 (hra.trans haM)
  have hcoef : r p / cap p * (1 - r p) ≤ 1 := by
    calc
      _ ≤ 1 * (1 - r p) := mul_le_mul_of_nonneg_right hratio (sub_nonneg.mpr hr1.le)
      _ ≤ 1 := by linarith
  have hu := h.1
  have hsum : r p / cap p * energy p a w ≤ (a - r p) + (s.1 - r p) := by
    have h := mul_le_mul_of_nonneg_right hcoef hu
    have hs := step_u_lower hp hp1 ‹Triangle p a w›
    unfold energy
    linarith only [h, hs]
  have heta : c * (r p / cap p) = eta p := by
    unfold c eta
    field_simp [hM.ne']
  have hstep : energy p s.1 s.2 = energy p a w - loss p a w := step_energy p a w
  rw [step_energy, hstep]
  have haLoss := loss_lower hp hp1 h
  have hsLoss := loss_lower hp hp1 hs
  have hmul := mul_le_mul_of_nonneg_left hsum hc
  rw [← mul_assoc, heta] at hmul
  linarith only [hmul, haLoss, hsLoss]

private theorem encode_bounds {p a w : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (h : Triangle p a w) :
    p * (1 - p)^2 ≤ divisor01 p (encode p a w) ∧
    p^2 / (1 + (1 - p)) ≤ divisor11 p (encode p a w) := by
  obtain ⟨hra, haM, _, _⟩ := triangle_geometry hp hp1 h
  have hcap : p * (1 - cap p) = p^2 / (1 + (1 - p)) := by
    have hden : 0 < 1 + (1 - p) := by linarith
    unfold cap
    field_simp [hden.ne']
    ring
  constructor
  · dsimp only [divisor01, encode, Prod.fst]
    have h := mul_le_mul_of_nonneg_left hra hp.le
    unfold r at h
    linarith
  · rw [← hcap]
    have h := mul_le_mul_of_nonneg_left (sub_le_sub_left haM 1) hp.le
    dsimp only [divisor11, encode, Prod.fst]
    linarith

private theorem encode_step {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {s : ℝ × ℝ}
    (h : Triangle p s.1 s.2) :
    eq17 p (encode p s.1 s.2) = encode p (step p s).1 (step p s).2 := by
  have hden : 0 < 1 + (1 - p) := by linarith
  have hq : 0 < 1 - p := by linarith
  obtain ⟨h01, h11⟩ := encode_bounds hp hp1 h
  obtain ⟨hr, _, _, hM1⟩ := positive_parameters hp hp1
  obtain ⟨hra, haM, _, _⟩ := triangle_geometry hp hp1 h
  rw [eq17_eq19 ((by positivity : 0 < p * (1 - p)^2).trans_le h01)
    ((by positivity : 0 < p^2 / (1 + (1 - p))).trans_le h11)]
  exact step_eq19 hp.ne' (hr.trans_le hra).ne' (sub_pos.mpr (haM.trans_lt hM1)).ne'

private theorem encode_plane (p a w : ℝ) :
    (encode p a w).1 - (encode p a w).2.1 = p * r p := by
  simp only [encode]
  ring

/-- The rational and overlap recurrences agree on the invariant triangle. -/
theorem triangle_step {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (b : Blocks)
    (hplane : b.1 - b.2.1 = p * r p)
    (h : Triangle p (coordinates p b).1 (coordinates p b).2) :
    p * (1 - p)^2 ≤ divisor01 p b ∧ p^2 / (1 + (1 - p)) ≤ divisor11 p b ∧
    eq17 p b = eq19 p b ∧
    (eq19 p b).1 - (eq19 p b).2.1 = p * r p ∧
    Triangle p (coordinates p (eq19 p b)).1 (coordinates p (eq19 p b)).2 ∧
    energy p (coordinates p (eq19 p (eq19 p b))).1
      (coordinates p (eq19 p (eq19 p b))).2 ≤
      (1 - eta p) * energy p (coordinates p b).1 (coordinates p b).2 := by
  let a := (coordinates p b).1
  let w := (coordinates p b).2
  let s := step p (a, w)
  let t := step p s
  have hb : encode p a w = b := encode_coordinates hp.ne' hplane
  obtain ⟨h01, h11⟩ := encode_bounds hp hp1 h
  rw [hb] at h01 h11
  have hden : 0 < 1 + (1 - p) := by linarith
  have hq : 0 < 1 - p := by linarith
  have he := eq17_eq19 ((by positivity : 0 < p * (1 - p)^2).trans_le h01)
    ((by positivity : 0 < p^2 / (1 + (1 - p))).trans_le h11)
  have hs : Triangle p s.1 s.2 := step_triangle hp hp1 h
  have hstep : eq19 p b = encode p s.1 s.2 := by
    rw [← he, ← hb]
    exact encode_step hp hp1 h
  have ht : eq19 p (encode p s.1 s.2) = encode p t.1 t.2 := by
    obtain ⟨hr, _, _, hM1⟩ := positive_parameters hp hp1
    obtain ⟨hrs, hsM, _, _⟩ := triangle_geometry hp hp1 hs
    exact step_eq19 hp.ne' (hr.trans_le hrs).ne' (sub_pos.mpr (hsM.trans_lt hM1)).ne'
  refine ⟨h01, h11, he, ?_, ?_, ?_⟩
  · rw [hstep]
    exact encode_plane p s.1 s.2
  · rw [hstep, coordinates_encode hp.ne']
    exact hs
  · rw [congrArg (eq19 p) hstep, ht, coordinates_encode hp.ne']
    exact contraction hp hp1 h

/-- At a singular endpoint each of the four overlap values is assigned zero. -/
def EndpointRule (p : ℝ) (b : Blocks) : Prop :=
  divisor01 p b = 0 ∧ term0010 p b = 0 ∧ term0100 p b = 0 ∧
  term00110 p b = 0 ∧ term001100 p b = 0 ∧ eq17 p b = b

/-- The endpoint updates use the overlap recurrence and yield constant orbits. -/
theorem endpoint_orbits :
    (∀ n : ℕ, orbit 0 n = (1, 1, 0) ∧ orbit 1 n = (0, 0, 0)) ∧
    EndpointRule 0 (1, 1, 0) ∧ EndpointRule 1 (0, 0, 0) ∧
    divisor11 0 (1, 1, 0) = 0 ∧ divisor11 1 (0, 0, 0) = 1 := by
  have hzero : EndpointRule 0 (1, 1, 0) := by
    norm_num [EndpointRule, eq17, term0010, term0100, term00110, term001100,
      divisor01, divisor11, bayes]
  have hone : EndpointRule 1 (0, 0, 0) := by
    norm_num [EndpointRule, eq17, term0010, term0100, term00110, term001100,
      divisor01, divisor11, bayes]
  refine ⟨?_, hzero, hone, by norm_num [divisor11], by norm_num [divisor11]⟩
  intro n
  induction n with
  | zero => norm_num [orbit, initial]
  | succ n ih =>
      simp only [orbit, ih.1, ih.2]
      exact ⟨hzero.2.2.2.2.2, hone.2.2.2.2.2⟩

private theorem initial_triangle {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    Triangle p (coordinates p (initial p)).1 (coordinates p (initial p)).2 := by
  have hq : 0 < 1 - p := by linarith
  have hi : initial p = encode p (1 - p) (p * (1 - p)) := by
    simp only [initial, encode, r, Prod.mk.injEq]
    constructor
    · ring
    · constructor <;> ring
  rw [hi, coordinates_encode hp.ne']
  have hu : 1 - p - r p = p * (1 - p) := by unfold r; ring
  have hd : p * (1 - p) - r p * (1 - (1 - p)) = p^2 * (1 - p) := by
    unfold r
    ring
  refine ⟨?_, ?_, ?_⟩
  · change 0 ≤ 1 - p - r p
    rw [hu]
    positivity
  · change 0 ≤ p * (1 - p) - r p * (1 - (1 - p))
    rw [hd]
    positivity
  · change energy p (1 - p) (p * (1 - p)) ≤ _
    unfold energy
    rw [hu, hd]
    unfold r initialEnergy
    apply le_of_eq
    ring

def orbitEnergy (p : ℝ) (n : ℕ) : ℝ :=
  energy p (coordinates p (orbit p n)).1 (coordinates p (orbit p n)).2

/-- Interior orbits have positive divisors, obey Eq. (19) and contract every two steps. -/
def InteriorBasin (p : ℝ) : Prop :=
  0 < eta p ∧ eta p < 1 ∧ ∀ n : ℕ,
    (orbit p n).1 - (orbit p n).2.1 = p * r p ∧
    Triangle p (coordinates p (orbit p n)).1 (coordinates p (orbit p n)).2 ∧
    p * (1 - p)^2 ≤ divisor01 p (orbit p n) ∧
    p^2 / (1 + (1 - p)) ≤ divisor11 p (orbit p n) ∧
    orbit p (n + 1) = eq19 p (orbit p n) ∧
    orbitEnergy p (n + 2) ≤ (1 - eta p) * orbitEnergy p n

private theorem interior_basin {p : ℝ} (hp : 0 < p) (hp1 : p < 1) : InteriorBasin p := by
  have hgeometry : ∀ n : ℕ,
      (orbit p n).1 - (orbit p n).2.1 = p * r p ∧
      Triangle p (coordinates p (orbit p n)).1 (coordinates p (orbit p n)).2 := by
    intro n
    induction n with
    | zero =>
        refine ⟨?_, initial_triangle hp hp1⟩
        change (1 - p)^2 - (1 - p)^3 = p * r p
        unfold r
        ring
    | succ n ih =>
        obtain ⟨_, _, he, hplane, htriangle, _⟩ :=
          triangle_step hp hp1 (orbit p n) ih.1 ih.2
        rw [orbit, he]
        exact ⟨hplane, htriangle⟩
  have hdata := fun n => triangle_step hp hp1 (orbit p n) (hgeometry n).1 (hgeometry n).2
  have hrec : ∀ n : ℕ, orbit p (n + 1) = eq19 p (orbit p n) :=
    fun n => (hdata n).2.2.1
  refine ⟨(eta_mem hp hp1).1, (eta_mem hp hp1).2, fun n => ?_⟩
  obtain ⟨h01, h11, _, _, _, hcontract⟩ := hdata n
  refine ⟨(hgeometry n).1, (hgeometry n).2, h01, h11, hrec n, ?_⟩
  simpa only [orbitEnergy, hrec (n + 1), hrec n] using hcontract

private theorem orbit_energy_nonincreasing {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (h : InteriorBasin p) (n : ℕ) : orbitEnergy p (n + 1) ≤ orbitEnergy p n := by
  obtain ⟨hplane, htriangle, _, _, _, _⟩ := h.2.2 n
  let a := (coordinates p (orbit p n)).1
  let w := (coordinates p (orbit p n)).2
  have hc : encode p a w = orbit p n := encode_coordinates hp.ne' hplane
  have hs : orbit p (n + 1) = encode p (step p (a, w)).1 (step p (a, w)).2 := by
    rw [orbit, ← hc]
    exact encode_step hp hp1 htriangle
  unfold orbitEnergy
  rw [hs, coordinates_encode hp.ne', step_energy]
  obtain ⟨hr, _, _, hM1⟩ := positive_parameters hp hp1
  obtain ⟨hra, haM, _, _⟩ := triangle_geometry hp hp1 htriangle
  have ha1 : 0 < 1 - a := sub_pos.mpr (haM.trans_lt hM1)
  have hu : 0 ≤ a - r p := htriangle.1
  exact sub_le_self _ (by unfold loss; positivity)

private theorem orbit_energy_bound {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (h : InteriorBasin p) (n : ℕ) :
    orbitEnergy p n ≤ (1 - eta p)^(n / 2) * initialEnergy p := by
  have h0 := (h.2.2 0).2.1.2.2
  change orbitEnergy p 0 ≤ initialEnergy p at h0
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · simpa using h0
    rcases n with _ | n
    · simpa using (orbit_energy_nonincreasing hp hp1 h 0).trans h0
    have hc : 0 ≤ 1 - eta p := sub_nonneg.mpr h.2.1.le
    have hd : (n + 2) / 2 = n / 2 + 1 := by omega
    calc
      orbitEnergy p (n + 2) ≤ (1 - eta p) * orbitEnergy p n := (h.2.2 n).2.2.2.2.2
      _ ≤ (1 - eta p) * ((1 - eta p)^(n / 2) * initialEnergy p) :=
        mul_le_mul_of_nonneg_left (ih n (by omega)) hc
      _ = _ := by rw [hd, pow_succ]; ring

private theorem interior_limit {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (h : InteriorBasin p) :
    Tendsto (orbit p) atTop (𝓝 (target p)) := by
  obtain ⟨_, hr1, _, _⟩ := positive_parameters hp hp1
  let k := 1 - r p
  have hk : 0 < k := sub_pos.mpr hr1
  let a := fun n => (coordinates p (orbit p n)).1
  let w := fun n => (coordinates p (orbit p n)).2
  let u := fun n => a n - r p
  let d := fun n => w n - r p * (1 - a n)
  have htriangle : ∀ n : ℕ, Triangle p (a n) (w n) := fun n => (h.2.2 n).2.1
  have hE : ∀ n : ℕ, orbitEnergy p n = k * u n + d n := fun _ => rfl
  have hnonneg : ∀ n : ℕ, 0 ≤ orbitEnergy p n := fun n => by
    rw [hE]
    exact add_nonneg (mul_nonneg hk.le (htriangle n).1) (htriangle n).2.1
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr h.2.1.le) (by linarith only [h.1] : 1 - eta p < 1)).comp
    (Nat.tendsto_div_const_atTop (by decide : (2 : ℕ) ≠ 0))
  have htop : Tendsto (fun n : ℕ => (1 - eta p)^(n / 2) * initialEnergy p) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, zero_mul] using hpow.mul_const (initialEnergy p)
  have hEll := squeeze_zero hnonneg (orbit_energy_bound hp hp1 h) htop
  have hu : Tendsto u atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (htriangle n).1) (g := fun n => orbitEnergy p n / k)
    · intro n
      apply (le_div_iff₀ hk).2
      rw [hE]
      linarith only [(htriangle n).2.1]
    · simpa only [zero_div] using hEll.div_const k
  have hd : Tendsto d atTop (𝓝 0) :=
    squeeze_zero (fun n => (htriangle n).2.1) (fun n => by
      rw [hE]
      linarith only [mul_nonneg hk.le (htriangle n).1]) hEll
  have ha : Tendsto a atTop (𝓝 (r p)) := by
    have he : (fun n => u n + r p) = a := by funext n; dsimp [u]; ring
    simpa only [he, zero_add] using hu.add_const (r p)
  have hw : Tendsto w atTop (𝓝 (r p * (1 - r p))) := by
    have he : (fun n => d n + r p * (1 - a n)) = w := by funext n; dsimp [d]; ring
    simpa only [he, zero_add] using hd.add ((ha.const_sub 1).const_mul (r p))
  have hx := (ha.const_mul p).const_sub (1 - p)
  have hy := hx.sub_const (p * r p)
  have hz := (ha.sub hw).const_mul p
  have horbit : orbit p = fun n => encode p (a n) (w n) := by
    funext n
    exact (encode_coordinates hp.ne' (h.2.2 n).1).symm
  rw [horbit]
  have htarget : target p =
      (1 - p - p * r p, 1 - p - p * r p - p * r p, p * (r p - r p * (1 - r p))) := by
    simp only [target, r, Prod.mk.injEq]
    exact ⟨True.intro, by ring, by ring⟩
  rw [htarget]
  exact hx.prodMk_nhds (hy.prodMk_nhds hz)

/-- Fukś–Jin, arXiv:2601.00479v1, §5, Proposition 5.1 (PDF Proposition 4). -/
theorem result : ∀ p ∈ Set.Icc (0 : ℝ) 1,
    Tendsto (orbit p) atTop (𝓝 (target p)) ∧ (0 < p → p < 1 → InteriorBasin p) := by
  intro p hp
  obtain ⟨hp0, hp1⟩ := hp
  refine ⟨?_, interior_basin⟩
  rcases eq_or_lt_of_le hp0 with rfl | hp0
  · have h : orbit 0 = fun _ => (1, 1, 0) := funext fun n => (endpoint_orbits.1 n).1
    rw [h, show target 0 = (1, 1, 0) by norm_num [target]]
    exact tendsto_const_nhds
  rcases eq_or_lt_of_le hp1 with rfl | hp1
  · have h : orbit 1 = fun _ => (0, 0, 0) := funext fun n => (endpoint_orbits.1 n).2
    rw [h, show target 1 = (0, 0, 0) by norm_num [target]]
    exact tendsto_const_nhds
  exact interior_limit hp0 hp1 (interior_basin hp0 hp1)

end D5.S3.StatisticalMechanics.CellularAutomata.FuksJinRule56528
