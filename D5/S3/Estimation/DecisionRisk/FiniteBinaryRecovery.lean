/- GID: D5/S3/Estimation/DecisionRisk/FiniteBinaryRecovery
   generality: G
   mirror-B: D5/B/S3/Estimation/DecisionRisk/FiniteBinaryRecovery
   mirror-E: none(waiver:finite-algebraic-proof)
   anchors: []
   utility: none
   digest: Exact finite minimax total variation for a two-row stochastic recovery. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact finite minimax recovery through a binary readout

A stochastic two-row reconstruction serves the entire affine family.
The two endpoint inequalities determine the admissible decoder cone, and
the two normalized class deficits give the exact attainable TV budget.
-/

noncomputable section
open scoped Classical

namespace D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery

def outHi (hi α β : ℝ) : ℝ := hi * α + (1 - hi) * β
def outLo (lo α β : ℝ) : ℝ := lo * α + (1 - lo) * β
private def scaledA (lo hi p q : ℝ) : ℝ := (1 - lo) * p - (1 - hi) * q
private def scaledB (lo hi p q : ℝ) : ℝ := hi * q - lo * p

private theorem forwardA (lo hi α β : ℝ) :
    scaledA lo hi (outHi hi α β) (outLo lo α β) = (hi - lo) * α := by
  unfold scaledA outHi outLo
  grind

private theorem forwardB (lo hi α β : ℝ) :
    scaledB lo hi (outHi hi α β) (outLo lo α β) = (hi - lo) * β := by
  unfold scaledB outHi outLo
  grind

private theorem backwardHi (lo hi p q : ℝ) :
    outHi hi (scaledA lo hi p q) (scaledB lo hi p q) = (hi - lo) * p := by
  unfold scaledA scaledB outHi
  grind

private theorem backwardLo (lo hi p q : ℝ) :
    outLo lo (scaledA lo hi p q) (scaledB lo hi p q) = (hi - lo) * q := by
  unfold scaledA scaledB outLo
  grind

private theorem cone (lo hi p q : ℝ) :
    (0 ≤ scaledA lo hi p q ∧ 0 ≤ scaledB lo hi p q) ↔
      ((1 - hi) * q ≤ (1 - lo) * p ∧ lo * p ≤ hi * q) := by
  unfold scaledA scaledB
  grind

private theorem pointwise_feasible (lo hi p q : ℝ) (h : lo < hi) :
    (∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ outHi hi α β = p ∧ outLo lo α β = q) ↔
      ((1 - hi) * q ≤ (1 - lo) * p ∧ lo * p ≤ hi * q) := by
  have hd : 0 < hi - lo := by grind
  constructor
  · rintro ⟨α, β, ha, hb, hp, hq⟩
    apply (cone lo hi p q).mp
    rw [← hp, ← hq, forwardA, forwardB]
    exact ⟨mul_nonneg (le_of_lt hd) ha, mul_nonneg (le_of_lt hd) hb⟩
  · intro hcone
    obtain ⟨ha, hb⟩ := (cone lo hi p q).mpr hcone
    let α := scaledA lo hi p q / (hi - lo)
    let β := scaledB lo hi p q / (hi - lo)
    have eα : (hi - lo) * α = scaledA lo hi p q := by
      dsimp [α]
      grind
    have eβ : (hi - lo) * β = scaledB lo hi p q := by
      dsimp [β]
      grind
    have hap : 0 ≤ α := mul_nonneg ha (le_of_lt (inv_pos.mpr hd))
    have hbp : 0 ≤ β := mul_nonneg hb (le_of_lt (inv_pos.mpr hd))
    refine ⟨α, β, hap, hbp, ?_, ?_⟩
    · have e := backwardHi lo hi p q
      rw [← eα, ← eβ] at e
      unfold outHi at *
      grind
    · have e := backwardLo lo hi p q
      rw [← eα, ← eβ] at e
      unfold outLo at *
      grind

def mass {ι : Type} (xs : List ι) (f : ι → ℝ) : ℝ :=
  match xs with
  | [] => 0
  | i :: is => f i + mass is f

private theorem mass_scaledA {ι : Type} (xs : List ι) (lo hi : ℝ) (p q : ι → ℝ) :
    mass xs (fun i => scaledA lo hi (p i) (q i)) =
      scaledA lo hi (mass xs p) (mass xs q) := by
  induction xs with
  | nil => simp [mass, scaledA]
  | cons i is ih =>
    simp only [mass, ih]
    unfold scaledA
    grind

private theorem mass_scaledB {ι : Type} (xs : List ι) (lo hi : ℝ) (p q : ι → ℝ) :
    mass xs (fun i => scaledB lo hi (p i) (q i)) =
      scaledB lo hi (mass xs p) (mass xs q) := by
  induction xs with
  | nil => simp [mass, scaledB]
  | cons i is ih =>
    simp only [mass, ih]
    unfold scaledB
    grind

private theorem mass_div {ι : Type} (xs : List ι) (f : ι → ℝ) (d : ℝ) :
    mass xs (fun i => f i / d) = mass xs f / d := by
  induction xs with
  | nil => simp [mass, div_eq_mul_inv]
  | cons i is ih =>
    simp only [mass]
    rw [ih]
    simp only [div_eq_mul_inv]
    grind

private theorem normalized_columns {ι : Type} (xs : List ι) (lo hi : ℝ) (p q : ι → ℝ)
    (h : lo < hi) (hp : mass xs p = 1) (hq : mass xs q = 1) :
    mass xs (fun i => scaledA lo hi (p i) (q i) / (hi - lo)) = 1 ∧
      mass xs (fun i => scaledB lo hi (p i) (q i) / (hi - lo)) = 1 := by
  have hn : hi - lo ≠ 0 := by grind
  constructor
  · rw [mass_div, mass_scaledA, hp, hq]
    unfold scaledA
    grind
  · rw [mass_div, mass_scaledB, hp, hq]
    unfold scaledB
    grind

/-- An event violating the second cone inequality cannot be repaired for less
than its violation divided by the sum of the two nonnegative coefficients. -/
private theorem event_lower_cone (lo hi p q p' q' δ : ℝ)
    (hl : 0 ≤ lo) (hh : 0 ≤ hi)
    (hc : lo * p' ≤ hi * q') (hp : p - δ ≤ p') (hq : q' ≤ q + δ) :
    lo * p - hi * q ≤ (lo + hi) * δ := by
  have e₁ := mul_le_mul_of_nonneg_left hp hl
  have e₂ := mul_le_mul_of_nonneg_left hq hh
  grind

/-- Positive parity event: a conditional baseline deficit times half the
parity separation is unavoidable under any feasible repair. -/
private theorem parity_event_lower (r k b u p q δ : ℝ) (hr : 0 < r)
    (hk : 0 ≤ k) (hl : 0 ≤ r - k)
    (hc : (r - k) * p ≤ (r + k) * q)
    (hp : b + k * u - δ ≤ p) (hq : q ≤ b - k * u + δ) :
    k * (u - b / r) ≤ δ := by
  have hh : 0 ≤ r + k := by grind
  have h := event_lower_cone (r-k) (r+k) (b+k*u) (b-k*u) p q δ hl hh hc hp hq
  have hb : r * (b / r) = b := by grind
  have lhs : (r - k) * (b + k * u) - (r + k) * (b - k * u) =
      (2 * r) * (k * (u - b / r)) := by grind
  have rhs : r - k + (r + k) = 2 * r := by grind
  rw [lhs, rhs] at h
  by_cases he : δ < k * (u - b / r)
  · have hpos : 0 < 2 * r := by grind
    have hx := mul_lt_mul_of_pos_left he hpos
    grind
  · grind

/-- The positive-deficit event attains the sum of positive parts. -/
private theorem maximal_event_deficit {ι : Type} (xs : List ι) (d : ι → ℝ) :
    mass (xs.filter (fun i => decide (0 < d i))) d =
      mass xs (fun i => if 0 < d i then d i else 0) := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    by_cases h : 0 < d i
    · simp [h, mass, ih]
    · simp [h, mass, ih, zero_add]

/-- No other event has larger deficit. -/
private theorem event_deficit_le {ι : Type} (xs : List ι) (d : ι → ℝ) (f : ι → Bool) :
    mass (xs.filter f) d ≤ mass xs (fun i => if 0 < d i then d i else 0) := by
  induction xs with
  | nil => simp [mass]
  | cons i is ih =>
    cases hf : f i <;> by_cases h : 0 < d i <;>
      simp [hf, h, mass] <;> grind

/-- Moving t from the high endpoint to the low endpoint preserves pointwise
feasibility if it clears the deficit without crossing k*u. -/
private theorem transfer_feasible (r k b u t : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hk : 0 ≤ k) (hb : 0 ≤ b) (ht : k * (u - b / r) ≤ t) (htu : t ≤ k * u) :
    (1 - (r + k)) * (b - k*u + t) ≤ (1 - (r - k)) * (b + k*u - t) ∧
    (r - k) * (b + k*u - t) ≤ (r + k) * (b - k*u + t) := by
  have hbr : r * (b / r) = b := by grind
  have hprod : 0 ≤ (1-r) * (k*u - t) :=
    mul_nonneg (by grind) (by grind)
  have hkb : 0 ≤ k * b := mul_nonneg hk hb
  have hb2 : 0 ≤ r * (t - k * (u - b / r)) :=
    mul_nonneg (le_of_lt hr) (by grind)
  have e : r * (t - k * (u - b / r)) = r * t - r * (k*u) + k*b := by grind
  rw [e] at hb2
  constructor <;> grind

def posPart (x : ℝ) : ℝ := if 0 < x then x else 0
private def transfer (ell d : ℝ) : ℝ := posPart d - ell * posPart (-d)

private theorem transfer_in_interval (r k b u ell : ℝ)
    (hr : 0 < r) (hk : 0 ≤ k) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hell : 0 ≤ ell) (hell1 : ell ≤ 1) :
    k * (u - b / r) ≤ transfer ell (k * (u - b / r)) ∧
      transfer ell (k * (u - b / r)) ≤ k * u := by
  have hb' : 0 ≤ b / r := mul_nonneg hb (le_of_lt (inv_pos.mpr hr))
  have hkb := mul_nonneg hk hb'
  have hku := mul_nonneg hk hu
  generalize hd : k * (u - b / r) = d
  have hd' : d ≤ k * u := by grind
  unfold transfer posPart
  by_cases h : 0 < d
  · have hn : ¬0 < -d := by grind
    simp [h, hn]
    grind
  · by_cases hn : 0 < -d
    · have e₁ := mul_nonneg hell (le_of_lt hn)
      have e₂ := mul_le_mul_of_nonneg_right hell1 (le_of_lt hn)
      simp [h, hn]
      constructor <;> grind
    · simp [h, hn]
      constructor <;> grind

private theorem mass_transfer {ι : Type} (xs : List ι) (d : ι → ℝ) (ell : ℝ) :
    mass xs (fun i => transfer ell (d i)) =
      mass xs (fun i => posPart (d i)) - ell * mass xs (fun i => posPart (-d i)) := by
  induction xs with
  | nil => simp [mass]
  | cons i is ih =>
    simp only [mass, ih]
    unfold transfer
    grind

private theorem balance_transfer {ι : Type} (xs : List ι) (d : ι → ℝ) (e target : ℝ)
    (he : 0 < e) (ht : 0 ≤ target) (hte : target ≤ e)
    (hp : mass xs (fun i => posPart (d i)) = e)
    (hn : mass xs (fun i => posPart (-d i)) = e) :
    let ell := (e - target) / e
    0 ≤ ell ∧ ell ≤ 1 ∧ mass xs (fun i => transfer ell (d i)) = target := by
  let ell := (e - target) / e
  change 0 ≤ ell ∧ ell ≤ 1 ∧ _
  have hnum : 0 ≤ e - target := by grind
  have hpos : 0 ≤ ell := mul_nonneg hnum (le_of_lt (inv_pos.mpr he))
  have hmul : ell * e = e - target := by
    dsimp [ell]
    grind
  have hle : ell ≤ 1 := by
    by_cases hx : 1 < ell
    · have hbad := mul_lt_mul_of_pos_right hx he
      grind
    · grind
  refine ⟨hpos, hle, ?_⟩
  rw [mass_transfer, hp, hn, hmul]
  grind

private theorem mass_deficit_split {ι : Type} (xs : List ι) (d : ι → ℝ) :
    mass xs d = mass xs (fun i => posPart (d i)) - mass xs (fun i => posPart (-d i)) := by
  induction xs with
  | nil => simp [mass]
  | cons i is ih =>
    simp only [mass]
    have aux : d i = posPart (d i) - posPart (-d i) := by
      unfold posPart
      by_cases hp : 0 < d i <;> by_cases hn : 0 < -d i <;> simp [hp, hn] <;> grind
    grind

private theorem transfer_pos (ell d : ℝ) (he : 0 ≤ ell) :
    posPart (transfer ell d) = posPart d := by
  unfold transfer posPart
  by_cases hp : 0 < d
  · have hn : ¬0 < -d := by grind
    simp only [ite_eq_left hp, ite_eq_right hn, mul_zero, sub_zero]
  · by_cases hn : 0 < -d
    · have ez := mul_nonneg he (le_of_lt hn)
      have hh : ¬0 < 0 - ell * -d := by grind
      simp only [ite_eq_right hp, ite_eq_left hn, ite_eq_right hh]
    · simp only [ite_eq_right hp, ite_eq_right hn, mul_zero, sub_zero, lt_self_iff_false, ite_false]

private theorem transfer_neg (ell d : ℝ) (he : 0 ≤ ell) :
    posPart (-(transfer ell d)) = ell * posPart (-d) := by
  unfold transfer posPart
  by_cases hp : 0 < d
  · have hn : ¬0 < -d := by grind
    simp only [ite_eq_left hp, ite_eq_right hn, mul_zero, sub_zero]
  · by_cases hn : 0 < -d
    · have ez := mul_nonneg he (le_of_lt hn)
      simp only [ite_eq_right hp, ite_eq_left hn, zero_sub, neg_neg]
      split <;> grind
    · simp only [ite_eq_right hp, ite_eq_right hn, mul_zero, sub_zero, neg_zero, lt_self_iff_false, ite_false]

set_option maxHeartbeats 500000 in
/-- Balance transfers from two classes in opposite directions, without
increasing the gross movement beyond the larger class's deficit. -/
private theorem two_class_balance (e f : ℝ) (he : 0 ≤ e) (hf : 0 ≤ f) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧
      e + b*f = max e f ∧ a*e + f = max e f := by
  have coeff (x y : ℝ) (hy : 0 ≤ y) (hxy : y ≤ x) (hx : 0 < x) :
      ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ z*x = x-y := by
    let z := (x-y)/x
    have hz : 0 ≤ z := mul_nonneg (by grind) (le_of_lt (inv_pos.mpr hx))
    have hm : z*x = x-y := by dsimp [z]; grind
    refine ⟨z, hz, ?_, hm⟩
    by_cases h : 1 < z
    · have hbad := mul_lt_mul_of_pos_right h hx
      grind
    · grind
  by_cases h : e < f
  · obtain ⟨b, hb, hb1, hb2⟩ := coeff f e he (le_of_lt h) (by grind)
    have hm : max e f = f := by
      simp [max_eq_right (le_of_lt h)]
    exact ⟨0, b, by grind, by grind, hb, hb1, by grind, by grind⟩
  · have hfe : f ≤ e := by grind
    have hm : max e f = e := by
      exact max_eq_left hfe
    by_cases hzero : e = 0
    · exact ⟨0, 0, by grind, by grind, by grind, by grind, by grind, by grind⟩
    · obtain ⟨a, ha, ha1, ha2⟩ := coeff e f hf hfe (by grind)
      exact ⟨a, 0, ha, ha1, by grind, by grind, by grind, by grind⟩

private theorem mass_append {ι : Type} (xs ys : List ι) (f : ι → ℝ) :
    mass (xs ++ ys) f = mass xs f + mass ys f := by
  induction xs with
  | nil => simp [mass, zero_add]
  | cons i is ih => simp only [List.cons_append, mass, ih]; grind

private theorem mass_map {ι κ : Type} (xs : List ι) (g : ι → κ) (f : κ → ℝ) :
    mass (xs.map g) f = mass xs (fun i => f (g i)) := by
  induction xs with
  | nil => rfl
  | cons i is ih => simp only [List.map_cons, mass, ih]

private theorem mass_scale {ι : Type} (xs : List ι) (f : ι → ℝ) (a : ℝ) :
    mass xs (fun i => a * f i) = a * mass xs f := by
  induction xs with
  | nil => simp [mass, mul_zero]
  | cons i is ih => simp only [mass, ih]; grind

private theorem mass_nonnegative {ι : Type} (xs : List ι) (f : ι → ℝ)
    (h : ∀ i, 0 ≤ f i) : 0 ≤ mass xs f := by
  induction xs with
  | nil => simp [mass]
  | cons i is ih =>
    have hi := h i
    simp only [mass]
    grind

private theorem posPart_nonneg (d : ℝ) : 0 ≤ posPart d := by
  unfold posPart
  split <;> grind

private def joined (xs ys : List ℝ) (a b : ℝ) : List ℝ :=
  xs.map (transfer a) ++ ys.map (fun d => -(transfer b d))

/-- The two-class transport has zero net mass, and movement in either
direction equals the larger of the two class deficits. -/
private theorem joined_attains {xs ys : List ℝ}
    (hx : mass xs id = 0) (hy : mass ys id = 0) :
    let e := mass xs posPart
    let f := mass ys posPart
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧
      mass (joined xs ys a b) id = 0 ∧
      mass (joined xs ys a b) posPart = max e f ∧
      mass (joined xs ys a b) (fun d => posPart (-d)) = max e f := by
  dsimp only
  have he := mass_nonnegative xs posPart posPart_nonneg
  have hf := mass_nonnegative ys posPart posPart_nonneg
  have hx' := mass_deficit_split xs id
  have hy' := mass_deficit_split ys id
  simp only [id_eq, hx, hy] at hx' hy'
  have ex : mass xs (fun d => posPart (-d)) = mass xs posPart := by grind
  have ey : mass ys (fun d => posPart (-d)) = mass ys posPart := by grind
  obtain ⟨a,b,ha,ha1,hb,hb1,hm,hn⟩ := two_class_balance _ _ he hf
  have mp : mass (joined xs ys a b) posPart = max (mass xs posPart) (mass ys posPart) := by
    unfold joined
    rw [mass_append, mass_map, mass_map]
    simp only [transfer_pos a _ ha, transfer_neg b _ hb]
    rw [mass_scale, ey]
    exact hm
  have mn : mass (joined xs ys a b) (fun d => posPart (-d)) =
      max (mass xs posPart) (mass ys posPart) := by
    unfold joined
    rw [mass_append, mass_map, mass_map]
    have enn : ∀ d : ℝ, -(-d) = d := by intro d; grind
    simp only [enn, transfer_neg a _ ha, transfer_pos b _ hb]
    rw [mass_scale, ex]
    exact hn
  refine ⟨a,b,ha,ha1,hb,hb1,?_,mp,mn⟩
  have e := mass_deficit_split (joined xs ys a b) id
  simpa only [id_eq, mp, mn] using e.trans (by grind)

private def absPiecewise (d : ℝ) : ℝ := posPart d + posPart (-d)

private theorem mass_abs_split (xs : List ℝ) :
    mass xs absPiecewise = mass xs posPart + mass xs (fun d => posPart (-d)) := by
  induction xs with
  | nil => simp [mass]
  | cons i is ih =>
    simp only [mass, ih]
    unfold absPiecewise
    grind

/-- Signed-transport version of half the L1 error. -/
private theorem joined_half_l1 {xs ys : List ℝ}
    (hx : mass xs id = 0) (hy : mass ys id = 0) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧
      mass (joined xs ys a b) id = 0 ∧
      mass (joined xs ys a b) absPiecewise / 2 = max (mass xs posPart) (mass ys posPart) := by
  obtain ⟨a,b,ha,ha1,hb,hb1,hnet,hp,hn⟩ := joined_attains hx hy
  refine ⟨a,b,ha,ha1,hb,hb1,hnet,?_⟩
  rw [mass_abs_split, hp, hn]
  grind

private theorem mass_abs_split_fn {ι : Type} (xs : List ι) (d : ι → ℝ) :
    mass xs (fun i => absPiecewise (d i)) =
      mass xs (fun i => posPart (d i)) + mass xs (fun i => posPart (-d i)) := by
  induction xs with
  | nil => simp [mass]
  | cons i is ih => simp only [mass, ih]; unfold absPiecewise; grind

/-- For signed finite mass summing to zero the positive-deficit event
attains half-L1, and no event has greater signed mass. -/
private theorem half_l1_is_max_event {ι : Type} (xs : List ι) (d : ι → ℝ)
    (hd : mass xs d = 0) :
    (∀ f : ι → Bool, mass (xs.filter f) d ≤ mass xs (fun i => absPiecewise (d i)) / 2) ∧
      mass (xs.filter (fun i => decide (0 < d i))) d = mass xs (fun i => absPiecewise (d i)) / 2 := by
  have eq := mass_deficit_split xs d
  rw [hd] at eq
  have ha := mass_abs_split_fn xs d
  have hm : mass xs (fun i => posPart (d i)) = mass xs (fun i => absPiecewise (d i)) / 2 := by
    grind
  constructor
  · intro f
    rw [← hm]
    exact event_deficit_le xs d f
  · rw [← hm]
    exact maximal_event_deficit xs d

private theorem mass_add {ι : Type} (xs : List ι) (f g : ι → ℝ) :
    mass xs (fun i => f i + g i) = mass xs f + mass xs g := by
  induction xs with
  | nil => simp [mass]
  | cons i is ih => simp only [mass, ih]; grind

private theorem mass_sub {ι : Type} (xs : List ι) (f g : ι → ℝ) :
    mass xs (fun i => f i - g i) = mass xs f - mass xs g := by
  induction xs with
  | nil => simp [mass]
  | cons i is ih => simp only [mass, ih]; grind

private theorem mass_mono {ι : Type} (xs : List ι) (f g : ι → ℝ)
    (h : ∀ i, f i ≤ g i) : mass xs f ≤ mass xs g := by
  induction xs with
  | nil => simp [mass]
  | cons i is ih => have hi := h i; simp only [mass]; grind

private theorem mass_congr {ι : Type} (xs : List ι) (f g : ι → ℝ)
    (h : ∀ i ∈ xs, f i = g i) : mass xs f = mass xs g := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    simp only [mass]
    rw [h i (by simp), ih (fun j hj => h j (by simp [hj]))]

def halfL1 {ι : Type} (xs : List ι) (f g : ι → ℝ) : ℝ :=
  mass xs (fun i => absPiecewise (f i - g i)) / 2

private theorem event_error_le {ι : Type} (xs : List ι) (f g : ι → ℝ)
    (h : mass xs f = mass xs g) (event : ι → Bool) :
    mass (xs.filter event) f - mass (xs.filter event) g ≤ halfL1 xs f g := by
  have hz : mass xs (fun i => f i - g i) = 0 := by rw [mass_sub, h]; grind
  have hb := (half_l1_is_max_event xs (fun i => f i - g i) hz).1 event
  rw [mass_sub] at hb
  exact hb

/-- Any normalized repair satisfying the pointwise cone pays at least the
positive-part baseline deficit in this class, scaled by half the parity gap. -/
private theorem finite_parity_lower {ι : Type} (xs : List ι) (tag : ι → Bool)
    (base uniform p q pp qq : ι → ℝ) (r k err : ℝ)
    (hr : 0 < r) (hk : 0 ≤ k) (hl : 0 ≤ r - k)
    (hdata : ∀ i, tag i = true → p i = base i + k * uniform i ∧ q i = base i - k * uniform i)
    (hcone : ∀ i, (r-k) * pp i ≤ (r+k) * qq i)
    (hp : mass xs p = mass xs pp) (hq : mass xs qq = mass xs q)
    (hep : halfL1 xs p pp ≤ err) (heq : halfL1 xs qq q ≤ err) :
    k * mass (xs.filter tag) (fun i => posPart (uniform i - base i / r)) ≤ err := by
  let f := fun i => uniform i - base i / r
  let event := (xs.filter tag).filter (fun i => decide (0 < f i))
  let b := mass event base
  let u := mass event uniform
  have hfilter : event = xs.filter (fun i => tag i && decide (0 < f i)) := by
    simp [event, List.filter_filter, Bool.and_comm]
  have hevent {i : ι} (hi : i ∈ event) : tag i = true := by
    exact (List.mem_filter.mp ((List.mem_filter.mp hi).1)).2
  have hP : mass event p = b + k*u := by
    rw [mass_congr event p (fun i => base i + k * uniform i)
      (fun i hi => (hdata i (hevent hi)).1), mass_add, mass_scale]
  have hQ : mass event q = b - k*u := by
    rw [mass_congr event q (fun i => base i - k * uniform i)
      (fun i hi => (hdata i (hevent hi)).2), mass_sub, mass_scale]
  have hc := mass_mono event _ _ hcone
  rw [mass_scale, mass_scale] at hc
  have ep := event_error_le xs p pp hp (fun i => tag i && decide (0 < f i))
  have eq := event_error_le xs qq q hq (fun i => tag i && decide (0 < f i))
  rw [← hfilter, hP] at ep
  rw [← hfilter, hQ] at eq
  have low := parity_event_lower r k b u (mass event pp) (mass event qq) err hr hk hl hc (by grind) (by grind)
  have em := maximal_event_deficit (xs.filter tag) f
  change mass event f = mass (xs.filter tag) (fun i => posPart (f i)) at em
  have em' : mass event f = u - b / r := by
    dsimp only [f, b, u]
    rw [mass_sub, mass_div]
  change k * mass (xs.filter tag) (fun i => posPart (f i)) ≤ err
  rw [← em, em']
  exact low

private theorem halfL1_symm {ι : Type} (xs : List ι) (p q : ι → ℝ) :
    halfL1 xs p q = halfL1 xs q p := by
  unfold halfL1
  have h : ∀ i : ι, absPiecewise (p i-q i) = absPiecewise (q i-p i) := by
    intro i
    have h₁ : -(p i-q i) = q i-p i := by grind
    have h₂ : -(q i-p i) = p i-q i := by grind
    simp only [absPiecewise, h₁, h₂]
    grind
  rw [mass_congr xs _ _ (fun i _ => h i)]

/-- Apply the two cone inequalities on opposite parity classes. -/
private theorem finite_two_parity_lower {ι : Type} (xs : List ι) (tag : ι → Bool)
    (base uniform p q pp qq : ι → ℝ) (r k err : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (hk : 0 ≤ k)
    (hl : 0 ≤ r-k) (hh : r+k ≤ 1)
    (hpos : ∀ i, tag i = true → p i = base i + k * uniform i ∧ q i = base i - k * uniform i)
    (hneg : ∀ i, tag i = false → q i = base i + k * uniform i ∧ p i = base i - k * uniform i)
    (hconeA : ∀ i, (1-(r+k)) * qq i ≤ (1-(r-k)) * pp i)
    (hconeB : ∀ i, (r-k) * pp i ≤ (r+k) * qq i)
    (hp : mass xs p = mass xs pp) (hq : mass xs q = mass xs qq)
    (hep : halfL1 xs p pp ≤ err) (heq : halfL1 xs q qq ≤ err) :
    max (k * mass (xs.filter tag) (fun i => posPart (uniform i - base i / r)))
      (k * mass (xs.filter (fun i => !(tag i))) (fun i => posPart (uniform i - base i / (1-r)))) ≤ err := by
  have ha := finite_parity_lower xs tag base uniform p q pp qq r k err hr hk hl hpos hconeB hp hq.symm hep
    (by rw [halfL1_symm]; exact heq)
  have hc : ∀ i, (1-r-k) * qq i ≤ (1-r+k) * pp i := by
    intro i
    have e := hconeA i
    have e₁ : 1-r-k = 1-(r+k) := by grind
    have e₂ : 1-r+k = 1-(r-k) := by grind
    rw [e₁, e₂]
    exact e
  have hb := finite_parity_lower xs (fun i => !(tag i)) base uniform q p qq pp (1-r) k err
    (by grind) hk (by grind) (fun i hi => hneg i (by simpa using hi))
    hc hq hp.symm heq (by rw [halfL1_symm]; exact hep)
  exact max_le ha hb

/-- Finite feasible endpoint pairs yield two normalized nonnegative columns. -/
private theorem finite_feasible_columns {ι : Type} (xs : List ι) (lo hi : ℝ) (p q : ι → ℝ)
    (h : lo < hi) (hp : mass xs p = 1) (hq : mass xs q = 1)
    (hc : ∀ i, (1-hi)*q i ≤ (1-lo)*p i ∧ lo*p i ≤ hi*q i) :
    ∃ α β : ι → ℝ, mass xs α = 1 ∧ mass xs β = 1 ∧
      ∀ i, 0 ≤ α i ∧ 0 ≤ β i ∧ outHi hi (α i) (β i) = p i ∧
        outLo lo (α i) (β i) = q i := by
  let α := fun i => scaledA lo hi (p i) (q i) / (hi-lo)
  let β := fun i => scaledB lo hi (p i) (q i) / (hi-lo)
  have e := normalized_columns xs lo hi p q h hp hq
  refine ⟨α, β, e.1, e.2, ?_⟩
  intro i
  obtain ⟨a,b,ha,hb,ea,eb⟩ := (pointwise_feasible lo hi (p i) (q i) h).2 (hc i)
  have hn : hi-lo ≠ 0 := by grind
  have hA : scaledA lo hi (p i) (q i) = (hi-lo)*a := by rw [← ea, ← eb, forwardA]
  have hB : scaledB lo hi (p i) (q i) = (hi-lo)*b := by rw [← ea, ← eb, forwardB]
  have hα : α i = a := by
    dsimp [α]
    rw [hA, mul_div_cancel_left₀ a hn]
  have hβ : β i = b := by
    dsimp [β]
    rw [hB, mul_div_cancel_left₀ b hn]
  rw [hα,hβ]
  exact ⟨ha,hb,ea,eb⟩

private theorem finite_columns_iff {ι : Type} (xs : List ι) (lo hi : ℝ) (p q : ι → ℝ)
    (h : lo < hi) (hp : mass xs p = 1) (hq : mass xs q = 1) :
    (∃ α β : ι → ℝ, mass xs α = 1 ∧ mass xs β = 1 ∧
      ∀ i, 0 ≤ α i ∧ 0 ≤ β i ∧ outHi hi (α i) (β i) = p i ∧
        outLo lo (α i) (β i) = q i) ↔
    ∀ i, (1-hi)*q i ≤ (1-lo)*p i ∧ lo*p i ≤ hi*q i := by
  constructor
  · rintro ⟨a,b,_,_,hab⟩ i
    obtain ⟨ha,hb,ea,eb⟩ := hab i
    exact (pointwise_feasible lo hi (p i) (q i) h).1 ⟨a i,b i,ha,hb,ea,eb⟩
  · exact finite_feasible_columns xs lo hi p q h hp hq

/-- A feasible signed edit with zero net mass is an actual stochastic
reconstruction and charges half its L1 movement at either endpoint. -/
private theorem mass_repair_columns {ι : Type} (xs : List ι) (lo hi : ℝ)
    (p q edit : ι → ℝ) (h : lo < hi) (hp : mass xs p = 1) (hq : mass xs q = 1)
    (he : mass xs edit = 0)
    (hc : ∀ i, (1-hi)*(q i + edit i) ≤ (1-lo)*(p i - edit i) ∧
      lo*(p i - edit i) ≤ hi*(q i + edit i)) :
    (∃ α β : ι → ℝ, mass xs α = 1 ∧ mass xs β = 1 ∧ ∀ i,
      0 ≤ α i ∧ 0 ≤ β i ∧ outHi hi (α i) (β i) = p i - edit i ∧
        outLo lo (α i) (β i) = q i + edit i) ∧
    halfL1 xs p (fun i => p i - edit i) = mass xs (fun i => absPiecewise (edit i)) / 2 ∧
    halfL1 xs (fun i => q i + edit i) q = mass xs (fun i => absPiecewise (edit i)) / 2 := by
  have hp' : mass xs (fun i => p i - edit i) = 1 := by rw [mass_sub, hp, he]; grind
  have hq' : mass xs (fun i => q i + edit i) = 1 := by rw [mass_add, hq, he]; grind
  refine ⟨finite_feasible_columns xs lo hi _ _ h hp' hq' hc, ?_, ?_⟩
  · unfold halfL1
    rw [mass_congr xs _ (fun i => absPiecewise (edit i))]
    intro i _
    have e : p i - (p i - edit i) = edit i := by grind
    rw [e]
  · unfold halfL1
    rw [mass_congr xs _ (fun i => absPiecewise (edit i))]
    intro i _
    have e : q i + edit i - q i = edit i := by grind
    rw [e]

private theorem mass_partition {ι : Type} (xs : List ι) (tag : ι → Bool) (f : ι → ℝ) :
    mass xs f = mass (xs.filter tag) f + mass (xs.filter (fun i => !(tag i))) f := by
  induction xs with
  | nil => simp [mass]
  | cons i is ih =>
    cases h : tag i <;> simp [mass,h] <;> grind

private def parityEdit {ι : Type} (tag : ι → Bool) (dp dm : ι → ℝ) (a b : ℝ) (i : ι) : ℝ :=
  if tag i then transfer a (dp i) else -(transfer b (dm i))

private theorem mass_parity_edit {ι : Type} (xs : List ι) (tag : ι → Bool)
    (dp dm : ι → ℝ) (a b : ℝ) (f : ℝ → ℝ) :
    mass xs (fun i => f (parityEdit tag dp dm a b i)) =
      mass (joined ((xs.filter tag).map dp) ((xs.filter (fun i => !(tag i))).map dm) a b) f := by
  rw [mass_partition xs tag, joined, mass_append, mass_map, mass_map, mass_map, mass_map]
  congr 1
  · apply mass_congr
    intro i hi
    have ht := (List.mem_filter.mp hi).2
    simp [parityEdit, ht]
  · apply mass_congr
    intro i hi
    have ht : tag i = false := by
      have e := (List.mem_filter.mp hi).2
      simpa using e
    simp [parityEdit, ht]

private theorem parity_edit_half_l1 {ι : Type} (xs : List ι) (tag : ι → Bool) (dp dm : ι → ℝ)
    (hp : mass (xs.filter tag) dp = 0)
    (hm : mass (xs.filter (fun i => !(tag i))) dm = 0) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧
      mass xs (parityEdit tag dp dm a b) = 0 ∧
      mass xs (fun i => absPiecewise (parityEdit tag dp dm a b i)) / 2 =
        max (mass (xs.filter tag) (fun i => posPart (dp i)))
            (mass (xs.filter (fun i => !(tag i))) (fun i => posPart (dm i))) := by
  have hx : mass ((xs.filter tag).map dp) id = 0 := by rw [mass_map]; exact hp
  have hy : mass ((xs.filter (fun i => !(tag i))).map dm) id = 0 := by rw [mass_map]; exact hm
  obtain ⟨a,b,ha,ha1,hb,hb1,hnet,hab⟩ := joined_half_l1 hx hy
  refine ⟨a,b,ha,ha1,hb,hb1,?_,?_⟩
  · exact (mass_parity_edit xs tag dp dm a b id).trans hnet
  · rw [mass_parity_edit xs tag dp dm a b absPiecewise]
    rw [mass_map, mass_map] at hab
    exact hab

private theorem finite_parity_upper {ι : Type} (xs : List ι) (tag : ι → Bool)
    (base uniform p q : ι → ℝ) (r k : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (hk : 0 < k)
    (hb : ∀ i, 0 ≤ base i) (hu : ∀ i, 0 ≤ uniform i)
    (hp : mass xs p = 1) (hq : mass xs q = 1)
    (hpos : ∀ i, tag i = true → p i = base i + k*uniform i ∧ q i = base i - k*uniform i)
    (hneg : ∀ i, tag i = false → q i = base i + k*uniform i ∧ p i = base i - k*uniform i)
    (hdp : mass (xs.filter tag) (fun i => k*(uniform i-base i/r)) = 0)
    (hdm : mass (xs.filter (fun i => !(tag i))) (fun i => k*(uniform i-base i/(1-r))) = 0) :
    ∃ α β : ι → ℝ, mass xs α = 1 ∧ mass xs β = 1 ∧
      (∀ i, 0 ≤ α i ∧ 0 ≤ β i) ∧
      let target := max
        (mass (xs.filter tag) (fun i => posPart (k*(uniform i-base i/r))))
        (mass (xs.filter (fun i => !(tag i))) (fun i => posPart (k*(uniform i-base i/(1-r)))))
      halfL1 xs p (fun i => outHi (r+k) (α i) (β i)) = target ∧
      halfL1 xs (fun i => outLo (r-k) (α i) (β i)) q = target := by
  obtain ⟨a,b,ha,ha1,hb',hb1,hn,he⟩ := parity_edit_half_l1 xs tag _ _ hdp hdm
  let edit := parityEdit tag (fun i => k*(uniform i-base i/r))
    (fun i => k*(uniform i-base i/(1-r))) a b
  have hc : ∀ i, (1-(r+k))*(q i+edit i) ≤ (1-(r-k))*(p i-edit i) ∧
      (r-k)*(p i-edit i) ≤ (r+k)*(q i+edit i) := by
    intro i
    cases ht : tag i
    · obtain ⟨eq,ep⟩ := hneg i ht
      have hrr : 0 < 1-r := by grind
      have hrr1 : 1-r ≤ 1 := by grind
      obtain ⟨hlo,hhi⟩ := transfer_in_interval (1-r) k (base i) (uniform i) b
        hrr (le_of_lt hk) (hb i) (hu i) hb' hb1
      obtain ⟨hA,hB⟩ := transfer_feasible (1-r) k _ _ _ hrr hrr1 (le_of_lt hk) (hb i) hlo hhi
      simp only [edit, parityEdit, ht, Bool.false_eq_true, ite_false, ep, eq]
      constructor <;> grind
    · obtain ⟨ep,eq⟩ := hpos i ht
      obtain ⟨hlo,hhi⟩ := transfer_in_interval r k (base i) (uniform i) a
        hr (le_of_lt hk) (hb i) (hu i) ha ha1
      obtain ⟨hA,hB⟩ := transfer_feasible r k _ _ _ hr (le_of_lt hr1) (le_of_lt hk) (hb i) hlo hhi
      simpa [edit, parityEdit, ht, ep, eq] using And.intro hA hB
  obtain ⟨⟨α,β,hα,hβ,hcols⟩,e1,e2⟩ :=
    mass_repair_columns xs _ _ p q edit (by grind) hp hq hn hc
  refine ⟨α,β,hα,hβ,fun i => ⟨(hcols i).1,(hcols i).2.1⟩,?_,?_⟩
  · rw [show (fun i => outHi (r+k) (α i) (β i)) = (fun i => p i-edit i) from funext (fun i => (hcols i).2.2.1)]
    exact e1.trans he
  · rw [show (fun i => outLo (r-k) (α i) (β i)) = (fun i => q i+edit i) from funext (fun i => (hcols i).2.2.2)]
    exact e2.trans he

private theorem posPart_scale (k x : ℝ) (hk : 0 ≤ k) :
    posPart (k*x) = k * posPart x := by
  unfold posPart
  by_cases h : 0 < x
  · by_cases hk' : 0 < k
    · have hpos := mul_pos hk' h
      simp [h, hpos]
    · have hk0 : k = 0 := by grind
      simp [hk0]
  · have hx : 0 ≤ -x := by grind
    have hh := mul_nonneg hk hx
    have hm : ¬0 < k*x := by grind
    simp [h, hm]

/-- Exact feasible budget for two rational affine endpoints of a binary
experiment, under positive half-contrast and zero total conditional deficits. -/
private theorem finite_parity_budget_iff {ι : Type} (xs : List ι) (tag : ι → Bool)
    (base uniform p q : ι → ℝ) (r k err : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (hk : 0 < k) (hl : 0 ≤ r-k) (hh : r+k ≤ 1)
    (hb : ∀ i, 0 ≤ base i) (hu : ∀ i, 0 ≤ uniform i)
    (hp : mass xs p = 1) (hq : mass xs q = 1)
    (hpos : ∀ i, tag i = true → p i = base i+k*uniform i ∧ q i = base i-k*uniform i)
    (hneg : ∀ i, tag i = false → q i = base i+k*uniform i ∧ p i = base i-k*uniform i)
    (hdp : mass (xs.filter tag) (fun i => k*(uniform i-base i/r)) = 0)
    (hdm : mass (xs.filter (fun i => !(tag i))) (fun i => k*(uniform i-base i/(1-r))) = 0) :
    (∃ α β : ι → ℝ, mass xs α = 1 ∧ mass xs β = 1 ∧
      (∀ i, 0 ≤ α i ∧ 0 ≤ β i) ∧
      halfL1 xs p (fun i => outHi (r+k) (α i) (β i)) ≤ err ∧
      halfL1 xs q (fun i => outLo (r-k) (α i) (β i)) ≤ err) ↔
    max (k * mass (xs.filter tag) (fun i => posPart (uniform i-base i/r)))
      (k * mass (xs.filter (fun i => !(tag i))) (fun i => posPart (uniform i-base i/(1-r)))) ≤ err := by
  constructor
  · rintro ⟨α,β,hα,hβ,hcols,hp',hq'⟩
    let pp := fun i => outHi (r+k) (α i) (β i)
    let qq := fun i => outLo (r-k) (α i) (β i)
    have hpa : mass xs p = mass xs pp := by
      unfold pp outHi
      rw [mass_add, mass_scale, mass_scale, hα, hβ, hp]
      grind
    have hqa : mass xs q = mass xs qq := by
      unfold qq outLo
      rw [mass_add, mass_scale, mass_scale, hα, hβ, hq]
      grind
    have hc : ∀ i, (1-(r+k))*qq i ≤ (1-(r-k))*pp i ∧
        (r-k)*pp i ≤ (r+k)*qq i := by
      intro i
      exact (pointwise_feasible (r-k) (r+k) (pp i) (qq i) (by grind)).1
        ⟨α i,β i,(hcols i).1,(hcols i).2,rfl,rfl⟩
    exact finite_two_parity_lower xs tag base uniform p q pp qq r k err hr hr1
      (le_of_lt hk) hl hh hpos hneg (fun i => (hc i).1) (fun i => (hc i).2) hpa hqa hp' hq'
  · intro herr
    obtain ⟨α,β,hα,hβ,hcols,ep,eq⟩ := finite_parity_upper xs tag base uniform p q r k
      hr hr1 hk hb hu hp hq hpos hneg hdp hdm
    simp only [posPart_scale k _ (le_of_lt hk), mass_scale] at ep eq
    refine ⟨α,β,hα,hβ,hcols,?_,?_⟩
    · rw [ep]
      exact herr
    · rw [halfL1_symm, eq]
      exact herr

private theorem conditional_deficit_mass_zero {ι : Type} (xs : List ι) (base uniform : ι → ℝ)
    (r k : ℝ) (hr : 0 < r) (hb : mass xs base = r) (hu : mass xs uniform = 1) :
    mass xs (fun i => k*(uniform i-base i/r)) = 0 := by
  rw [mass_scale,mass_sub,mass_div,hu,hb]
  grind

private theorem posPart_add_le (x y : ℝ) :
    posPart (x+y) ≤ posPart x + posPart y := by
  unfold posPart
  by_cases h : 0 < x+y <;> by_cases hx : 0 < x <;> by_cases hy : 0 < y <;>
    simp [h,hx,hy] <;> grind

private theorem absPiecewise_scale (a x : ℝ) (ha : 0 ≤ a) : absPiecewise (a*x) = a * absPiecewise x := by
  have h : -(a*x) = a*(-x) := by grind
  unfold absPiecewise
  rw [h, posPart_scale a x ha, posPart_scale a (-x) ha]
  grind

private theorem absPiecewise_add_le (x y : ℝ) : absPiecewise (x+y) ≤ absPiecewise x + absPiecewise y := by
  have h : -(x+y) = -x + -y := by grind
  unfold absPiecewise
  rw [h]
  have e := posPart_add_le x y
  have f := posPart_add_le (-x) (-y)
  grind

def affine {ι : Type} (a : ℝ) (p q : ι → ℝ) (i : ι) : ℝ := a*p i + (1-a)*q i

private theorem halfL1_affine_le {ι : Type} (xs : List ι) (p q pp qq : ι → ℝ)
    (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    halfL1 xs (affine a p q) (affine a pp qq) ≤
      a * halfL1 xs p pp + (1-a) * halfL1 xs q qq := by
  have hbar : 0 ≤ 1-a := by grind
  have h (i : ι) : absPiecewise (affine a p q i - affine a pp qq i) ≤
      a * absPiecewise (p i-pp i) + (1-a) * absPiecewise (q i-qq i) := by
    have e : affine a p q i - affine a pp qq i =
        a*(p i-pp i) + (1-a)*(q i-qq i) := by unfold affine; grind
    rw [e, ← absPiecewise_scale a _ ha, ← absPiecewise_scale (1-a) _ hbar]
    exact absPiecewise_add_le _ _
  have e := mass_mono xs _ _ h
  rw [mass_add, mass_scale, mass_scale] at e
  unfold halfL1
  grind

theorem affine_budget_iff {ι : Type} (xs : List ι) (p q pp qq : ι → ℝ) (err : ℝ) :
    (∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      halfL1 xs (affine a p q) (affine a pp qq) ≤ err) ↔
    (halfL1 xs p pp ≤ err ∧ halfL1 xs q qq ≤ err) := by
  constructor
  · intro h
    have e₁ := h 1 (by norm_num) (by norm_num)
    have e₀ := h 0 (by norm_num) (by norm_num)
    have a₁ (f g : ι → ℝ) : affine 1 f g = f := by funext i; unfold affine; grind
    have a₀ (f g : ι → ℝ) : affine 0 f g = g := by funext i; unfold affine; grind
    rw [a₁, a₁] at e₁
    rw [a₀, a₀] at e₀
    exact ⟨e₁,e₀⟩
  · rintro ⟨hp,hq⟩ a ha ha1
    have h := halfL1_affine_le xs p q pp qq a ha ha1
    have e₁ := mul_le_mul_of_nonneg_left hp ha
    have hbar : 0 ≤ 1-a := by grind
    have e₂ := mul_le_mul_of_nonneg_left hq hbar
    grind

/-- With zero contrast, the constant kernel reproduces the baseline. -/
private theorem zero_contrast_reconstruct {ι : Type} (xs : List ι) (base : ι → ℝ)
    (r : ℝ) (h : mass xs base = 1) (hn : ∀ i, 0 ≤ base i) :
    ∃ α β : ι → ℝ, mass xs α = 1 ∧ mass xs β = 1 ∧
      (∀ i, 0 ≤ α i ∧ 0 ≤ β i) ∧
      (∀ a : ℝ, halfL1 xs (affine a base base)
        (affine a (fun i => outHi r (α i) (β i)) (fun i => outLo r (α i) (β i))) = 0) := by
  refine ⟨base,base,h,h,fun i => ⟨hn i,hn i⟩,?_⟩
  intro a
  have hi : (fun i => outHi r (base i) (base i)) = base := by
    funext i; unfold outHi; grind
  have lo : (fun i => outLo r (base i) (base i)) = base := by
    funext i; unfold outLo; grind
  rw [hi,lo]
  unfold halfL1
  have e : (fun i => absPiecewise (affine a base base i - affine a base base i)) =
      (fun _ : ι => 0) := by
    funext i
    have z : affine a base base i - affine a base base i = 0 := by grind
    rw [z]
    unfold absPiecewise posPart; grind
  rw [e]
  have z : mass xs (fun _ : ι => 0) = 0 := by
    clear h
    induction xs with
    | nil => rfl
    | cons i is ih => rw [mass, ih]; grind
  rw [z]
  grind

/-- The same recovery columns work for every mixture, with an exact budget
criterion derived from the two normalized parity classes. -/
private theorem finite_mixture_budget_iff {ι : Type} (xs : List ι) (tag : ι → Bool)
    (base uniform p q : ι → ℝ) (r k err : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (hk : 0 < k) (hl : 0 ≤ r-k) (hh : r+k ≤ 1)
    (hb : ∀ i, 0 ≤ base i) (hu : ∀ i, 0 ≤ uniform i)
    (hp : mass xs p = 1) (hq : mass xs q = 1)
    (hpos : ∀ i, tag i = true → p i = base i+k*uniform i ∧ q i = base i-k*uniform i)
    (hneg : ∀ i, tag i = false → q i = base i+k*uniform i ∧ p i = base i-k*uniform i)
    (hbp : mass (xs.filter tag) base = r)
    (hbm : mass (xs.filter (fun i => !(tag i))) base = 1-r)
    (hup : mass (xs.filter tag) uniform = 1)
    (hum : mass (xs.filter (fun i => !(tag i))) uniform = 1) :
    (∃ α β : ι → ℝ, mass xs α = 1 ∧ mass xs β = 1 ∧
      (∀ i, 0 ≤ α i ∧ 0 ≤ β i) ∧
      (∀ a : ℝ, 0 ≤ a → a ≤ 1 →
        halfL1 xs (affine a p q)
          (fun i => outHi (a*(r+k)+(1-a)*(r-k)) (α i) (β i)) ≤ err)) ↔
    max (k * mass (xs.filter tag) (fun i => posPart (uniform i-base i/r)))
      (k * mass (xs.filter (fun i => !(tag i))) (fun i => posPart (uniform i-base i/(1-r)))) ≤ err := by
  have hrbar : 0 < 1-r := by grind
  have dp := conditional_deficit_mass_zero (xs.filter tag) base uniform r k hr hbp hup
  have dm := conditional_deficit_mass_zero (xs.filter (fun i => !(tag i))) base uniform (1-r) k hrbar hbm hum
  rw [← finite_parity_budget_iff xs tag base uniform p q r k err
    hr hr1 hk hl hh hb hu hp hq hpos hneg dp dm]
  have e (a : ℝ) (α β : ι → ℝ) :
      (fun i => outHi (a*(r+k)+(1-a)*(r-k)) (α i) (β i)) =
      affine a (fun i => outHi (r+k) (α i) (β i)) (fun i => outLo (r-k) (α i) (β i)) := by
    funext i
    unfold affine outHi outLo
    grind
  constructor
  · rintro ⟨α,β,hα,hβ,hn,ha⟩
    have h := (affine_budget_iff xs p q _ _ err).1
      (fun a h₁ h₂ => by rw [← e a α β]; exact ha a h₁ h₂)
    exact ⟨α,β,hα,hβ,hn,h.1,h.2⟩
  · rintro ⟨α,β,hα,hβ,hn,hp',hq'⟩
    refine ⟨α,β,hα,hβ,hn,?_⟩
    intro a h₁ h₂
    rw [e a α β]
    exact (affine_budget_iff xs p q _ _ err).2 ⟨hp',hq'⟩ a h₁ h₂

/-- One exact real threshold, including zero contrast and degenerate
baseline parity masses. Positive contrast makes both class masses nonzero. -/
theorem finite_all_contrasts_budget_iff {ι : Type} (xs : List ι) (tag : ι → Bool)
    (base uniform p q : ι → ℝ) (r k err : ℝ)
    (hk : 0 ≤ k) (hl : 0 ≤ r-k) (hh : r+k ≤ 1)
    (hb : ∀ i, 0 ≤ base i) (hu : ∀ i, 0 ≤ uniform i)
    (hb₀ : mass xs base = 1)
    (hpos : ∀ i, tag i = true → p i = base i+k*uniform i ∧ q i = base i-k*uniform i)
    (hneg : ∀ i, tag i = false → q i = base i+k*uniform i ∧ p i = base i-k*uniform i)
    (hbp : mass (xs.filter tag) base = r)
    (hup : mass (xs.filter tag) uniform = 1)
    (hum : mass (xs.filter (fun i => !(tag i))) uniform = 1) :
    (∃ α β : ι → ℝ, mass xs α = 1 ∧ mass xs β = 1 ∧
      (∀ i, 0 ≤ α i ∧ 0 ≤ β i) ∧
      (∀ a : ℝ, 0 ≤ a → a ≤ 1 →
        halfL1 xs (affine a p q)
          (fun i => outHi (a*(r+k)+(1-a)*(r-k)) (α i) (β i)) ≤ err)) ↔
    (if k = 0 then 0 else
      max (k * mass (xs.filter tag) (fun i => posPart (uniform i-base i/r)))
        (k * mass (xs.filter (fun i => !(tag i))) (fun i => posPart (uniform i-base i/(1-r))))) ≤ err := by
  have hbm : mass (xs.filter (fun i => !(tag i))) base = 1-r := by
    have h := mass_partition xs tag base
    rw [hb₀, hbp] at h
    grind
  have hp_posmass : mass (xs.filter tag) p = r + k := by
    calc
      _ = mass (xs.filter tag) (fun i => base i + k * uniform i) :=
        mass_congr _ _ _ (fun i hi => (hpos i (List.mem_filter.mp hi).2).1)
      _ = _ := by rw [mass_add, mass_scale, hbp, hup, mul_one]
  have hq_posmass : mass (xs.filter tag) q = r - k := by
    calc
      _ = mass (xs.filter tag) (fun i => base i - k * uniform i) :=
        mass_congr _ _ _ (fun i hi => (hpos i (List.mem_filter.mp hi).2).2)
      _ = _ := by rw [mass_sub, mass_scale, hbp, hup, mul_one]
  have hfalse : ∀ i ∈ xs.filter (fun i => !(tag i)), tag i = false := by
    intro i hi
    simpa using (List.mem_filter.mp hi).2
  have hp_negmass : mass (xs.filter (fun i => !(tag i))) p = (1-r)-k := by
    calc
      _ = mass (xs.filter (fun i => !(tag i))) (fun i => base i - k * uniform i) :=
        mass_congr _ _ _ (fun i hi => (hneg i (hfalse i hi)).2)
      _ = _ := by rw [mass_sub, mass_scale, hbm, hum, mul_one]
  have hq_negmass : mass (xs.filter (fun i => !(tag i))) q = (1-r)+k := by
    calc
      _ = mass (xs.filter (fun i => !(tag i))) (fun i => base i + k * uniform i) :=
        mass_congr _ _ _ (fun i hi => (hneg i (hfalse i hi)).1)
      _ = _ := by rw [mass_add, mass_scale, hbm, hum, mul_one]
  have hp : mass xs p = 1 := by rw [mass_partition xs tag p, hp_posmass, hp_negmass]; ring
  have hq : mass xs q = 1 := by rw [mass_partition xs tag q, hq_posmass, hq_negmass]; ring
  by_cases hzero : k = 0
  · subst k
    have hpq (i : ι) : p i = base i ∧ q i = base i := by
      cases ht : tag i with
      | false =>
        obtain ⟨h₁,h₂⟩ := hneg i ht
        exact ⟨by grind,by grind⟩
      | true =>
        obtain ⟨h₁,h₂⟩ := hpos i ht
        exact ⟨by grind,by grind⟩
    have ep : p = base := funext fun i => (hpq i).1
    have eq : q = base := funext fun i => (hpq i).2
    rw [ep,eq]
    have mix (a : ℝ) : a*(r+0)+(1-a)*(r-0) = r := by grind
    simp only [mix]
    constructor
    · rintro ⟨α,β,_,_,_,h⟩
      have h₀ := h 0 (by norm_num) (by norm_num)
      have hn : 0 ≤ halfL1 xs (affine 0 base base) (fun i => outHi r (α i) (β i)) := by
        unfold halfL1
        rw [div_eq_mul_inv]
        apply mul_nonneg _ (le_of_lt (inv_pos.mpr (by norm_num : (0 : ℝ) < 2)))
        apply mass_nonnegative
        intro i
        have u := posPart_nonneg (affine 0 base base i - outHi r (α i) (β i))
        have v := posPart_nonneg (-(affine 0 base base i - outHi r (α i) (β i)))
        unfold absPiecewise
        grind
      exact le_trans hn h₀
    · intro herr
      obtain ⟨α,β,hα,hβ,hn,h⟩ := zero_contrast_reconstruct xs base r hb₀ hb
      refine ⟨α,β,hα,hβ,hn,?_⟩
      intro a _ _
      have e :
          affine a (fun i => outHi r (α i) (β i)) (fun i => outLo r (α i) (β i)) =
          (fun i => outHi r (α i) (β i)) := by
        funext i
        unfold affine outHi outLo
        grind
      have hz := h a
      rw [e] at hz
      rw [hz]
      exact herr
  · have hkp : 0 < k := by grind
    have hr : 0 < r := by grind
    have hr1 : r < 1 := by grind
    simpa only [ite_eq_right hzero] using
      finite_mixture_budget_iff xs tag base uniform p q r k err hr hr1 hkp hl hh
        hb hu hp hq hpos hneg hbp hbm hup hum

end D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery

open scoped BigOperators
namespace D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery.FinsetAdapter
open D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery

private theorem mass_map_sum {ι : Type} (xs : List ι) (f : ι → ℝ) :
    mass xs f = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [mass, ih]

theorem mass_toList {ι : Type} (S : Finset ι) (f : ι → ℝ) :
    mass S.toList f = ∑ s ∈ S, f s := by
  rw [mass_map_sum]
  change (Multiset.map f (S.toList : Multiset ι)).sum = _
  rw [Finset.coe_toList]
  rfl

theorem mass_filter_toList {ι : Type} (S : Finset ι) (b : ι → Bool) (f : ι → ℝ) :
    mass (S.toList.filter b) f = ∑ s ∈ S.filter (fun i => b i = true), f s := by
  rw [mass_map_sum]
  change (Multiset.map f (S.toList.filter b : Multiset ι)).sum = _
  rw [show (S.toList.filter b : Multiset ι) =
      Multiset.filter (fun i => b i = true) (S.toList : Multiset ι) by rfl, Finset.coe_toList]
  rfl

theorem tv_toList {ι : Type} (S : Finset ι) (p q : ι → ℝ) :
    halfL1 S.toList p q = (1/2 : ℝ) * ∑ s ∈ S, |p s-q s| := by
  unfold halfL1
  rw [mass_toList]
  have eq (x : ℝ) : absPiecewise x = |x| := by
    unfold absPiecewise D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery.posPart
    rcases lt_trichotomy x 0 with h | h | h
    · simp [not_lt_of_ge h.le, neg_pos.mpr h, abs_of_neg h]
    · simp [h]
    · simp [h, not_lt_of_ge (neg_nonpos.mpr h.le), abs_of_pos h]
  simp_rw [eq]
  ring

end D5.S3.Estimation.DecisionRisk.FiniteBinaryRecovery.FinsetAdapter
