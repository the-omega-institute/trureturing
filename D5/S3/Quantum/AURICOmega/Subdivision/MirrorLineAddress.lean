/- GID: D5/S3/Quantum/AURICOmega/Subdivision/MirrorLineAddress
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/MirrorLineAddress
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: When the subdivision constant has a real conjugate below -1, the rational directions on a face mirror line with a finite address are exactly a = b and 4 (-2)^k (a - b) = a + 2 b. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
On a face of the subdivision with constant `lam`, the backward reading takes a coordinate triple
`(x, y, z)`. When one coordinate is at least the sum of the other two it takes the corner step,
subtracting the other two from it and multiplying them by `θ = 1 / lam`; otherwise it takes the
central step `(x, y, z) ↦ (x + y - z, y + z - x, z + x - y)`. A direction reaches a vertex when two
coordinates vanish and the centre when all three are equal. On the mirror line `(a, b, b)` with
`t = a / b` the reading is one-dimensional: `t ↦ lam (t - 2)` for `t > 2`, `t ↦ 2 / t - 1` for
`t < 2`.

For an embedding `σ` of a field containing `lam` into the reals, the conjugate region
`s ≤ 2 / d - 1 ∨ d ≤ s` with `2 < d` is invariant under both conjugate maps `s ↦ σ lam (s - 2)` and
`s ↦ 2 / s - 1` when `d ^ 2 ≤ -σ lam (3 d - 2)`; it contains none of `0, 1, 2`.
Rational starting points are fixed by `σ`, so a rational `t > 2` never reaches `1` or `2`. On the
interval `(0, 2)` the central map is linearized by `w(u) = (u - 1) / (u + 2)`, which it multiplies by
`-2`. Together these give the complete list of rational starting points that reach `1` or `2`, and
the complete list of rational mirror-line directions of a face that reach a vertex or the centre.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress

open IntermediateField Polynomial

/-! ### The conjugate region -/

/-- Both conjugate maps send the region `s ≤ 2 / d - 1 ∨ d ≤ s` into itself. -/
private theorem region_step {κ d s : ℝ} (hd : 2 < d) (hκ : d ^ 2 ≤ κ * (3 * d - 2))
    (hs : s ≤ 2 / d - 1 ∨ d ≤ s) :
    (κ * (2 - s) ≤ 2 / d - 1 ∨ d ≤ κ * (2 - s)) ∧ (2 / s - 1 ≤ 2 / d - 1 ∨ d ≤ 2 / s - 1) := by
  have hd0 : 0 < d := by linarith
  have hde : d * (2 / d) = 2 := by field_simp
  have he0 : 0 < 2 / d := by positivity
  have he1 : 2 / d < 1 := by rw [div_lt_one hd0]; linarith
  have hκ1 : 1 < κ := by
    by_contra h
    push Not at h
    nlinarith
  rcases hs with hs | hs
  · have hs0 : s < 0 := by linarith
    refine ⟨Or.inr ?_, Or.inl ?_⟩
    · have h1 : κ * (3 - 2 / d) ≤ κ * (2 - s) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
      have h2 : d ≤ κ * (3 - 2 / d) := by
        have key : d * d ≤ d * (κ * (3 - 2 / d)) := by
          have : d * (κ * (3 - 2 / d)) = κ * (3 * d - 2) := by
            have : d * (κ * (3 - 2 / d)) = κ * (3 * d - d * (2 / d)) := by ring
            rw [this, hde]
          rw [this]; nlinarith
        exact le_of_mul_le_mul_left key hd0
      linarith
    · have : 2 / s < 0 := div_neg_of_pos_of_neg (by norm_num) hs0
      linarith
  · have hs0 : 0 < s := by linarith
    refine ⟨Or.inl ?_, Or.inl ?_⟩
    · have h1 : κ * (2 - s) ≤ 2 - s := by nlinarith
      have h2 : 3 ≤ d + 2 / d := by
        have : d * 3 ≤ d * (d + 2 / d) := by rw [mul_add, hde]; nlinarith
        exact le_of_mul_le_mul_left this hd0
      linarith
    · have : 2 / s ≤ 2 / d := div_le_div_of_nonneg_left (by norm_num) hd0 hs
      linarith

/-- Let `σ : K →+* ℝ` and `lam : K`, and let `2 < d` with `d ^ 2 ≤ -σ lam * (3 * d - 2)`. If
`σ t₀` lies in the region `s ≤ 2 / d - 1 ∨ d ≤ s`, then so does `σ t` for every `t` obtained from
`t₀` by finitely many steps `x ↦ lam * (x - 2)` or `x ↦ 2 / x - 1`, chosen arbitrarily. -/
theorem conj_region_of_reachable {K : Type*} [Field K] (σ : K →+* ℝ) (lam : K) {d : ℝ}
    (hd : 2 < d) (hκ : d ^ 2 ≤ -σ lam * (3 * d - 2)) {t₀ t : K}
    (h₀ : σ t₀ ≤ 2 / d - 1 ∨ d ≤ σ t₀)
    (h : Relation.ReflTransGen (fun x y : K => y = lam * (x - 2) ∨ y = 2 / x - 1) t₀ t) :
    σ t ≤ 2 / d - 1 ∨ d ≤ σ t := by
  induction h with
  | refl => exact h₀
  | @tail x y _ hxy ih =>
    have hinv := region_step hd hκ ih
    rcases hxy with rfl | rfl
    · have : σ (lam * (x - 2)) = -σ lam * (2 - σ x) := by
        simp only [map_mul, map_sub, map_ofNat]; ring
      rw [this]; exact hinv.1
    · have : σ (2 / x - 1) = 2 / σ x - 1 := by
        simp only [map_sub, map_div₀, map_ofNat, map_one]
      rw [this]; exact hinv.2

/-! ### The mirror line -/

/-- The backward reading on the mirror line: `t ↦ lam (t - 2)` for `t > 2`, otherwise
`t ↦ 2 / t - 1` (with `2 / 0 = 0`). -/
noncomputable def mirrorStep (lam t : ℝ) : ℝ := if 2 < t then lam * (t - 2) else 2 / t - 1

/-- The reading computed inside the field `ℚ⟮lam⟯`. -/
private noncomputable def stepK (lam : ℝ) (t : ℚ⟮lam⟯) : ℚ⟮lam⟯ :=
  if 2 < (t : ℝ) then AdjoinSimple.gen ℚ lam * (t - 2) else 2 / t - 1

private theorem coe_iterate_stepK (lam : ℝ) (n : ℕ) (t : ℚ⟮lam⟯) :
    (((stepK lam)^[n] t : ℚ⟮lam⟯) : ℝ) = (mirrorStep lam)^[n] (t : ℝ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    have h2 : ((2 : ℚ⟮lam⟯) : ℝ) = 2 := by norm_cast
    unfold stepK mirrorStep
    split_ifs <;> push_cast <;> simp [AdjoinSimple.coe_gen, h2]

/-- A rational `q > 2` never reaches `1` or `2`. -/
private theorem iterate_ne_of_two_lt {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℝ)
    (hσ : σ (AdjoinSimple.gen ℚ lam) < -1) {q : ℚ} (hq : 2 < q) (n : ℕ) :
    (mirrorStep lam)^[n] (q : ℝ) ≠ 1 ∧ (mirrorStep lam)^[n] (q : ℝ) ≠ 2 := by
  set g := AdjoinSimple.gen ℚ lam
  set κ := -σ g
  have hq' : (2 : ℝ) < q := by exact_mod_cast hq
  set d := min (q : ℝ) (3 * κ - 1) with hd_def
  have hd : 2 < d := lt_min hq' (by linarith)
  have hdκ : d ≤ 3 * κ - 1 := min_le_right _ _
  have hκ : d ^ 2 ≤ -σ g * (3 * d - 2) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hdκ) (sub_nonneg.2 hd.le)]
  have hreach : Relation.ReflTransGen (fun x y : ℚ⟮lam⟯ => y = g * (x - 2) ∨ y = 2 / x - 1)
      (q : ℚ⟮lam⟯) ((stepK lam)^[n] (q : ℚ⟮lam⟯)) := by
    induction n with
    | zero => exact Relation.ReflTransGen.refl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ih.tail ?_
      unfold stepK
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hR := conj_region_of_reachable σ g hd hκ
    (Or.inr (by rw [map_ratCast]; exact min_le_left _ _)) hreach
  have hcoe : (((q : ℚ⟮lam⟯)) : ℝ) = q := by
    change algebraMap ℚ⟮lam⟯ ℝ (q : ℚ⟮lam⟯) = q; simp
  rw [← hcoe, ← coe_iterate_stepK]
  have he : 2 / d < 1 := by rw [div_lt_one (by linarith)]; linarith
  refine ⟨fun h1 => ?_, fun h2 => ?_⟩
  · have : (stepK lam)^[n] (q : ℚ⟮lam⟯) = 1 := by
      apply (algebraMap ℚ⟮lam⟯ ℝ).injective; rw [map_one]; exact h1
    rw [this, map_one] at hR
    rcases hR with h | h <;> linarith
  · have : (stepK lam)^[n] (q : ℚ⟮lam⟯) = 2 := by
      apply (algebraMap ℚ⟮lam⟯ ℝ).injective; rw [map_ofNat]; exact h2
    rw [this, map_ofNat] at hR
    rcases hR with h | h <;> linarith

/-- A starting point `u ≤ 0` stays negative. -/
private theorem iterate_neg_of_nonpos (lam : ℝ) {u : ℝ} (hu : u ≤ 0) (n : ℕ) :
    (mirrorStep lam)^[n + 1] u < 0 := by
  have step : ∀ t : ℝ, t ≤ 0 → mirrorStep lam t < 0 := by
    intro t ht
    have : ¬ 2 < t := by linarith
    simp only [mirrorStep, this, ite_false]
    rcases ht.lt_or_eq with ht | rfl
    · have : 2 / t < 0 := div_neg_of_pos_of_neg (by norm_num) ht
      linarith
    · norm_num
  induction n with
  | zero => exact step u hu
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step _ ih.le

/-- If `4 (-2)^(k+1) (u - 1) = u + 2` with `u > 0`, then `2/3 ≤ u ≤ 10/7`. -/
private theorem bounds_of_succ {k : ℕ} {u : ℝ} (hu : 0 < u)
    (h : 4 * (-2) ^ (k + 1) * (u - 1) = u + 2) : 2 / 3 ≤ u ∧ u ≤ 10 / 7 := by
  have h4 : ((-2 : ℝ) ^ (k + 1)) ^ 2 = 4 ^ (k + 1) := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hc : (4 : ℝ) ≤ ((-2) ^ (k + 1)) ^ 2 := by
    rw [h4]; exact le_self_pow₀ (by norm_num) (by omega)
  have hsq : 64 * (u - 1) ^ 2 ≤ (u + 2) ^ 2 := by
    rw [← h]; nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (u - 1))]
  constructor <;> nlinarith [sq_nonneg (u - 1)]

/-- The central map multiplies `w(u) = (u - 1) / (u + 2)` by `-2`. -/
private theorem rel_succ_iff {k : ℕ} {u : ℝ} (hu : u ≠ 0) :
    4 * (-2) ^ k * ((2 / u - 1) - 1) = (2 / u - 1) + 2 ↔
      4 * (-2) ^ (k + 1) * (u - 1) = u + 2 := by
  have key : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
  rw [pow_succ]
  constructor
  · intro h
    linear_combination u * h - (8 * (-2 : ℝ) ^ k - 2) * key
  · intro h
    linear_combination u⁻¹ * h + (8 * (-2 : ℝ) ^ k + 1) * key

/-- Every rational starting point of the relation `4 (-2)^k (u - 1) = u + 2` reaches `2` after
`k` steps, through points of `(0, 2)`. -/
private theorem iterate_eq_two (lam : ℝ) :
    ∀ (k : ℕ) (u : ℝ), 0 < u → 4 * (-2) ^ k * (u - 1) = u + 2 →
      (mirrorStep lam)^[k] u = 2 := by
  intro k
  induction k with
  | zero => intro u _ h; simp only [Function.iterate_zero, id]; linarith
  | succ k ih =>
    intro u hu h
    obtain ⟨h1, h2⟩ := bounds_of_succ hu h
    have hm : mirrorStep lam u = 2 / u - 1 := by
      simp [mirrorStep, show ¬ (2 : ℝ) < u by linarith]
    rw [Function.iterate_succ_apply, hm]
    apply ih
    · have : 1 < 2 / u := by rw [lt_div_iff₀ hu]; linarith
      linarith
    · exact (rel_succ_iff hu.ne').2 h

/-- Let `lam` be real and `σ : ℚ⟮lam⟯ →+* ℝ` an embedding with `σ lam < -1`. A rational
starting point `q` reaches `1` or `2` under the mirror-line reading exactly when `q = 1` or
`4 (-2)^k (q - 1) = q + 2` for some `k`. -/
theorem mirrorStep_hits_iff {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℝ)
    (hσ : σ (AdjoinSimple.gen ℚ lam) < -1) (q : ℚ) :
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2 := by
  constructor
  · rintro ⟨n, hn⟩
    rcases le_or_gt q 0 with hq0 | hq0
    · exfalso
      cases n with
      | zero =>
        simp only [Function.iterate_zero, id] at hn
        have : (q : ℝ) ≤ 0 := by exact_mod_cast hq0
        rcases hn with h | h <;> linarith
      | succ n =>
        have := iterate_neg_of_nonpos lam (u := q) (by exact_mod_cast hq0) n
        rcases hn with h | h <;> linarith
    · induction n generalizing q with
      | zero =>
        simp only [Function.iterate_zero, id] at hn
        rcases hn with h | h
        · left; exact_mod_cast h
        · right; refine ⟨0, ?_⟩
          have : q = 2 := by exact_mod_cast h
          subst this; norm_num
      | succ n ih =>
        rcases lt_trichotomy q 2 with hq2 | rfl | hq2
        · rcases eq_or_ne q 1 with rfl | hq1
          · exact Or.inl rfl
          have hm : mirrorStep lam (q : ℝ) = ((2 / q - 1 : ℚ) : ℝ) := by
            have : ¬ (2 : ℝ) < q := by exact_mod_cast hq2.not_gt
            simp [mirrorStep, this]
          rw [Function.iterate_succ_apply, hm] at hn
          have hq' : 0 < 2 / q - 1 := by
            have : 1 < 2 / q := by rw [lt_div_iff₀ hq0]; linarith
            linarith
          rcases ih (2 / q - 1) hn hq' with h | ⟨k, hk⟩
          · exfalso; apply hq1
            have : 2 / q = 2 := by linarith
            field_simp at this; linarith
          · right; refine ⟨k + 1, ?_⟩
            have hk' : 4 * (-2 : ℝ) ^ k * ((2 / (q : ℝ) - 1) - 1) = (2 / (q : ℝ) - 1) + 2 := by
              exact_mod_cast hk
            exact_mod_cast (rel_succ_iff (by exact_mod_cast hq0.ne')).1 hk'
        · exact Or.inr ⟨0, by norm_num⟩
        · exact absurd hn (not_or.2 (iterate_ne_of_two_lt σ hσ hq2 (n + 1)))
  · rintro (rfl | ⟨k, hk⟩)
    · exact ⟨0, Or.inl (by simp)⟩
    · refine ⟨k, Or.inr (iterate_eq_two lam k _ ?_ (by exact_mod_cast hk))⟩
      by_contra h0
      push Not at h0
      have hq0 : q ≤ 0 := by exact_mod_cast h0
      have h4 : ((-2 : ℚ) ^ k) ^ 2 = 4 ^ k := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hc : (1 : ℚ) ≤ ((-2) ^ k) ^ 2 := by
        rw [h4]; exact one_le_pow₀ (by norm_num)
      have hsq : 16 * (q - 1) ^ 2 ≤ (q + 2) ^ 2 := by
        rw [← hk]; nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (q - 1))]
      nlinarith [sq_nonneg (q - 1)]

/-! ### The face dynamics -/

/-- The backward reading on a face with multiplier `θ`: the corner step when one coordinate is at
least the sum of the other two, otherwise the central step. -/
noncomputable def faceStep (θ : ℝ) (P : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if P.2.1 + P.2.2 ≤ P.1 then (P.1 - P.2.1 - P.2.2, θ * P.2.1, θ * P.2.2)
  else if P.1 + P.2.2 ≤ P.2.1 then (θ * P.1, P.2.1 - P.1 - P.2.2, θ * P.2.2)
  else if P.1 + P.2.1 ≤ P.2.2 then (θ * P.1, θ * P.2.1, P.2.2 - P.1 - P.2.1)
  else (P.1 + P.2.1 - P.2.2, P.2.1 + P.2.2 - P.1, P.2.2 + P.1 - P.2.1)

/-- A vertex direction: two coordinates vanish. -/
def IsVertex (P : ℝ × ℝ × ℝ) : Prop :=
  (P.1 = 0 ∧ P.2.1 = 0) ∨ (P.1 = 0 ∧ P.2.2 = 0) ∨ (P.2.1 = 0 ∧ P.2.2 = 0)

/-- The centre direction: all three coordinates are equal. -/
def IsCentre (P : ℝ × ℝ × ℝ) : Prop := P.1 = P.2.1 ∧ P.2.1 = P.2.2

/-- `P` is `(u, v, v)`, `(v, u, v)` or `(v, v, u)` with `u, v > 0` and `u = t v`. -/
private def Shape (P : ℝ × ℝ × ℝ) (t : ℝ) : Prop :=
  ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u = t * v ∧ (P = (u, v, v) ∨ P = (v, u, v) ∨ P = (v, v, u))

private theorem pos_of_shape {P : ℝ × ℝ × ℝ} {t : ℝ} (hP : Shape P t) : 0 < t := by
  obtain ⟨u, v, hu, hv, huv, -⟩ := hP
  by_contra h
  push Not at h
  nlinarith

/-- Off `t = 2` the face reading carries the shape with ratio `t` to the shape with ratio
`mirrorStep lam t`. -/
private theorem faceStep_shape {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) (ht2 : t ≠ 2)
    {P : ℝ × ℝ × ℝ} (hP : Shape P t) : Shape (faceStep (1 / lam) P) (mirrorStep lam t) := by
  obtain ⟨u, v, hu, hv, rfl, hP⟩ := hP
  have hlv : 0 < 1 / lam * v := by positivity
  rcases lt_or_gt_of_ne ht2 with hlt | hgt
  · have hm : mirrorStep lam t = 2 / t - 1 := by
      simp [mirrorStep, show ¬ (2 : ℝ) < t by linarith]
    have h1 : t * v < v + v := by nlinarith
    have h2 : 0 < 2 * v - t * v := by linarith
    have heq : 2 * v - t * v = (2 / t - 1) * (t * v) := by field_simp
    rw [hm]
    rcases hP with rfl | rfl | rfl <;> unfold faceStep <;> dsimp only <;>
      split_ifs <;> (try (exfalso; linarith))
    · exact ⟨2 * v - t * v, t * v, h2, hu, heq, Or.inr (Or.inl (by
        simp only [Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩))⟩
    · exact ⟨2 * v - t * v, t * v, h2, hu, heq, Or.inr (Or.inr (by
        simp only [Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩))⟩
    · exact ⟨2 * v - t * v, t * v, h2, hu, heq, Or.inl (by
        simp only [Prod.mk.injEq]; refine ⟨by ring, by ring, by ring⟩)⟩
  · have hm : mirrorStep lam t = lam * (t - 2) := by
      simp [mirrorStep, hgt]
    have h1 : v + v < t * v := by nlinarith
    have h2 : 0 < t * v - v - v := by linarith
    have heq : t * v - v - v = lam * (t - 2) * (1 / lam * v) := by field_simp; ring
    rw [hm]
    rcases hP with rfl | rfl | rfl <;> unfold faceStep <;> dsimp only <;>
      split_ifs <;> (try (exfalso; linarith))
    · exact ⟨t * v - v - v, 1 / lam * v, h2, hlv, heq, Or.inl rfl⟩
    · exact ⟨t * v - v - v, 1 / lam * v, h2, hlv, heq, Or.inr (Or.inl rfl)⟩
    · exact ⟨t * v - v - v, 1 / lam * v, h2, hlv, heq, Or.inr (Or.inr rfl)⟩

/-- A shape with ratio `t ≠ 1` is neither a vertex nor the centre. -/
private theorem not_terminal_of_shape {P : ℝ × ℝ × ℝ} {t : ℝ} (hP : Shape P t) (ht1 : t ≠ 1) :
    ¬ IsVertex P ∧ ¬ IsCentre P := by
  obtain ⟨u, v, hu, hv, huv, hP⟩ := hP
  have hne : u ≠ v := by
    intro h; apply ht1
    have : t * v = 1 * v := by rw [← huv, h, one_mul]
    exact mul_right_cancel₀ hv.ne' this
  refine ⟨?_, ?_⟩
  · rcases hP with rfl | rfl | rfl <;> unfold IsVertex <;> dsimp only <;>
      rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> linarith
  · rcases hP with rfl | rfl | rfl <;> unfold IsCentre <;> dsimp only <;>
      rintro ⟨h, h'⟩
    · exact hne h
    · exact hne h.symm
    · exact hne h'.symm

/-- A shape with ratio `2` reaches a vertex after two steps, for every `θ > 0`. -/
private theorem vertex_of_shape_two {θ : ℝ} (hθ : 0 < θ) {P : ℝ × ℝ × ℝ} (hP : Shape P 2) :
    IsVertex ((faceStep θ)^[2] P) := by
  obtain ⟨u, v, -, hv, rfl, hP⟩ := hP
  have hw : 0 < θ * v := mul_pos hθ hv
  rw [Function.iterate_succ_apply, Function.iterate_one]
  have e : 2 * v - v - v = 0 := by ring
  rcases hP with rfl | rfl | rfl
  · have h1 : faceStep θ (2 * v, v, v) = (0, θ * v, θ * v) := by
      unfold faceStep; dsimp only
      split_ifs <;> (try (exfalso; linarith)); rw [e]
    rw [h1]; unfold faceStep IsVertex; dsimp only
    split_ifs <;> (try (exfalso; linarith))
    left; exact ⟨by ring, by ring⟩
  · have h1 : faceStep θ (v, 2 * v, v) = (θ * v, 0, θ * v) := by
      unfold faceStep; dsimp only
      split_ifs <;> (try (exfalso; linarith)); rw [e]
    rw [h1]; unfold faceStep IsVertex; dsimp only
    split_ifs <;> (try (exfalso; linarith))
    left; exact ⟨by ring, by ring⟩
  · have h1 : faceStep θ (v, v, 2 * v) = (θ * v, θ * v, 0) := by
      unfold faceStep; dsimp only
      split_ifs <;> (try (exfalso; linarith)); rw [e]
    rw [h1]; unfold faceStep IsVertex; dsimp only
    split_ifs <;> (try (exfalso; linarith))
    right; left; exact ⟨by ring, by ring⟩

/-- Every positive starting ratio of the relation `4 (-2)^k (u - 1) = u + 2` reaches a vertex. -/
private theorem vertex_of_rel {lam : ℝ} (hlam : 0 < lam) :
    ∀ (k : ℕ) (u : ℝ), 0 < u → 4 * (-2) ^ k * (u - 1) = u + 2 →
      ∀ P : ℝ × ℝ × ℝ, Shape P u → ∃ n : ℕ, IsVertex ((faceStep (1 / lam))^[n] P) := by
  intro k
  induction k with
  | zero =>
    intro u _ h P hP
    rw [pow_zero] at h
    have hu : u = 2 := by linarith
    subst hu
    exact ⟨2, vertex_of_shape_two (by positivity) hP⟩
  | succ k ih =>
    intro u hu h P hP
    obtain ⟨h1, h2⟩ := bounds_of_succ hu h
    have hm : mirrorStep lam u = 2 / u - 1 := by
      simp [mirrorStep, show ¬ (2 : ℝ) < u by linarith]
    have hS := faceStep_shape hlam hu (by intro h'; linarith) hP
    rw [hm] at hS
    have hpos : 0 < 2 / u - 1 := by
      have : 1 < 2 / u := by rw [lt_div_iff₀ hu]; linarith
      linarith
    obtain ⟨n, hn⟩ := ih (2 / u - 1) hpos ((rel_succ_iff hu.ne').2 h) _ hS
    exact ⟨n + 1, by rw [Function.iterate_succ_apply]; exact hn⟩

/-- For a rational ratio `q > 2` the shape persists along the whole orbit. -/
private theorem shape_orbit_of_two_lt {lam : ℝ} (hlam : 0 < lam) (σ : ℚ⟮lam⟯ →+* ℝ)
    (hσ : σ (AdjoinSimple.gen ℚ lam) < -1) {q : ℚ} (hq : 2 < q) {P : ℝ × ℝ × ℝ}
    (hP : Shape P q) (m : ℕ) :
    Shape ((faceStep (1 / lam))^[m] P) ((mirrorStep lam)^[m] (q : ℝ)) := by
  induction m with
  | zero => exact hP
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact faceStep_shape hlam (pos_of_shape ih) (iterate_ne_of_two_lt σ hσ hq m).2 ih

/-- A positive rational ratio whose face orbit reaches a vertex or the centre satisfies
`q = 1` or `4 (-2)^k (q - 1) = q + 2`. -/
private theorem rel_of_terminal {lam : ℝ} (hlam : 0 < lam) (σ : ℚ⟮lam⟯ →+* ℝ)
    (hσ : σ (AdjoinSimple.gen ℚ lam) < -1) :
    ∀ (n : ℕ) (q : ℚ) (P : ℝ × ℝ × ℝ), 0 < q → Shape P q →
      (IsVertex ((faceStep (1 / lam))^[n] P) ∨ IsCentre ((faceStep (1 / lam))^[n] P)) →
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2 := by
  intro n
  induction n with
  | zero =>
    intro q P _ hP hT
    by_contra hne
    have hq1 : (q : ℝ) ≠ 1 := fun h => hne (Or.inl (by exact_mod_cast h))
    have := not_terminal_of_shape hP hq1
    simp only [Function.iterate_zero, id] at hT
    tauto
  | succ n ih =>
    intro q P hq0 hP hT
    rcases lt_trichotomy q 2 with hq2 | rfl | hq2
    · rcases eq_or_ne q 1 with rfl | hq1
      · exact Or.inl rfl
      have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
      have hq2' : (q : ℝ) ≠ 2 := by
        intro h; have : q = 2 := by exact_mod_cast h
        linarith
      have hm : mirrorStep lam (q : ℝ) = ((2 / q - 1 : ℚ) : ℝ) := by
        have : ¬ (2 : ℝ) < q := by exact_mod_cast hq2.not_gt
        simp [mirrorStep, this]
      have hS := faceStep_shape hlam hq0' hq2' hP
      rw [hm] at hS
      rw [Function.iterate_succ_apply] at hT
      have hq' : 0 < 2 / q - 1 := by
        have : 1 < 2 / q := by rw [lt_div_iff₀ hq0]; linarith
        linarith
      rcases ih (2 / q - 1) _ hq' hS hT with h | ⟨k, hk⟩
      · exfalso; apply hq1
        have : 2 / q = 2 := by linarith
        field_simp at this; linarith
      · right; refine ⟨k + 1, ?_⟩
        have hk' : 4 * (-2 : ℝ) ^ k * ((2 / (q : ℝ) - 1) - 1) = (2 / (q : ℝ) - 1) + 2 := by
          exact_mod_cast hk
        exact_mod_cast (rel_succ_iff (by exact_mod_cast hq0.ne')).1 hk'
    · exact Or.inr ⟨0, by norm_num⟩
    · exfalso
      have hS := shape_orbit_of_two_lt hlam σ hσ hq2 hP (n + 1)
      have := not_terminal_of_shape hS (iterate_ne_of_two_lt σ hσ hq2 (n + 1)).1
      tauto

/-- Let `0 < lam` and let `σ : ℚ⟮lam⟯ →+* ℝ` be an embedding with `σ lam < -1`. For rationals
`a, b > 0`, the face reading with multiplier `1 / lam` started at `(a, b, b)` reaches a vertex or
the centre exactly when `a = b` or `4 (-2)^k (a - b) = a + 2 b` for some `k`. -/
theorem face_hits_iff {lam : ℝ} (hlam : 0 < lam) (σ : ℚ⟮lam⟯ →+* ℝ)
    (hσ : σ (AdjoinSimple.gen ℚ lam) < -1) (a b : ℚ) (ha : 0 < a) (hb : 0 < b) :
    (∃ n : ℕ, IsVertex ((faceStep (1 / lam))^[n] ((a : ℝ), (b : ℝ), (b : ℝ))) ∨
        IsCentre ((faceStep (1 / lam))^[n] ((a : ℝ), (b : ℝ), (b : ℝ)))) ↔
      a = b ∨ ∃ k : ℕ, 4 * (-2) ^ k * (a - b) = a + 2 * b := by
  have hb0 : b ≠ 0 := hb.ne'
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hS : Shape ((a : ℝ), (b : ℝ), (b : ℝ)) ((a / b : ℚ) : ℝ) :=
    ⟨a, b, by exact_mod_cast ha, hb', by push_cast; field_simp, Or.inl rfl⟩
  have hk_iff : ∀ k : ℕ, 4 * (-2 : ℚ) ^ k * (a / b - 1) = a / b + 2 ↔
      4 * (-2) ^ k * (a - b) = a + 2 * b := by
    intro k
    have e1 : a / b - 1 = (a - b) / b := by field_simp
    have e2 : a / b + 2 = (a + 2 * b) / b := by field_simp
    rw [e1, e2, ← mul_div_assoc, div_left_inj' hb0]
  constructor
  · rintro ⟨n, hn⟩
    rcases rel_of_terminal hlam σ hσ n _ _ (div_pos ha hb) hS hn with h | ⟨k, hk⟩
    · exact Or.inl ((div_eq_one_iff_eq hb0).1 h)
    · exact Or.inr ⟨k, (hk_iff k).1 hk⟩
  · rintro (rfl | ⟨k, hk⟩)
    · exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
    · obtain ⟨n, hn⟩ := vertex_of_rel hlam k _ (by exact_mod_cast div_pos ha hb)
        (by exact_mod_cast (hk_iff k).2 hk) _ hS
      exact ⟨n, Or.inl hn⟩

/-- The hypothesis on `σ` holds whenever `lam` is algebraic with a real conjugate below `-1`. -/
example {lam lam' : ℝ} (hint : IsIntegral ℚ lam) (hconj : aeval lam' (minpoly ℚ lam) = 0)
    (hlam' : lam' < -1) : ∃ σ : ℚ⟮lam⟯ →+* ℝ, σ (AdjoinSimple.gen ℚ lam) < -1 := by
  have hmem : lam' ∈ (minpoly ℚ lam).aroots ℝ := by
    rw [mem_aroots]
    exact ⟨minpoly.ne_zero hint, hconj⟩
  refine ⟨((algHomAdjoinIntegralEquiv ℚ hint).symm ⟨lam', hmem⟩ : ℚ⟮lam⟯ →ₐ[ℚ] ℝ), ?_⟩
  rw [RingHom.coe_coe, algHomAdjoinIntegralEquiv_symm_apply_gen]
  exact hlam'

end D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
