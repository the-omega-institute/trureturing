/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/PinnedCrossings/PinnedWalshContacts
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Walsh contacts for the lower exponent range. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedLpTemplates
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-! Omega original.

# Overlapping finite Walsh contacts

The two lists use the same nonconstant character coordinates, with a sign
coordinate on the second list. Distinct rows differ at exactly half the
full character set. The sign coordinate gives the exact mixed dual mass.
-/

open scoped BigOperators Topology
open Filter
namespace SimpleGraph.PinnedLp.Walsh

def Index : ℕ → Type
  | 0 => Unit
  | d + 1 => Bool × Index d

instance indexFintype (d : ℕ) : Fintype (Index d) := by
  induction d with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ d ih =>
    letI := ih
    change Fintype (Bool × Index d)
    infer_instance

instance indexDecidableEq (d : ℕ) : DecidableEq (Index d) := by
  induction d with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ d ih =>
    letI := ih
    change DecidableEq (Bool × Index d)
    infer_instance

def origin : (d : ℕ) → Index d
  | 0 => ()
  | d + 1 => (false, origin d)

instance indexNonempty (d : ℕ) : Nonempty (Index d) := ⟨origin d⟩

@[simp] theorem card_index (d : ℕ) : Fintype.card (Index d) = 2 ^ d := by
  induction d with
  | zero => exact Fintype.card_unique (α := Unit)
  | succ d ih =>
    change Fintype.card (Bool × Index d) = _
    simp [ih, pow_succ, Nat.mul_comm]

def entry : (d : ℕ) → Index d → Index d → ℝ
  | 0, _, _ => 1
  | d + 1, (b, i), (c, a) => (if b && c then -1 else 1) * entry d i a

theorem entry_sign (d : ℕ) (i a : Index d) :
    entry d i a = 1 ∨ entry d i a = -1 := by
  induction d with
  | zero => exact Or.inl rfl
  | succ d ih =>
    rcases i with ⟨b, i⟩
    rcases a with ⟨c, a⟩
    rcases ih i a with h | h <;> cases b <;> cases c <;>
      simp [entry, h]

theorem entry_symm (d : ℕ) (i a : Index d) : entry d i a = entry d a i := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rcases i with ⟨b, i⟩
    rcases a with ⟨c, a⟩
    simp [entry, Bool.and_comm, ih]

@[simp] theorem entry_origin (d : ℕ) (a : Index d) : entry d (origin d) a = 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rcases a with ⟨c, a⟩
    simp [entry, origin, ih]

@[simp] theorem entry_origin_right (d : ℕ) (i : Index d) :
    entry d i (origin d) = 1 := by rw [entry_symm, entry_origin]

/-- Orthogonality of the full tensor character table. -/
theorem row_inner (d : ℕ) (i j : Index d) :
    ∑ a, entry d i a * entry d j a = if i = j then (2 ^ d : ℕ) else 0 := by
  induction d with
  | zero =>
    cases i
    cases j
    change (∑ _ : Unit, (1 : ℝ) * 1) = ((if () = () then 2 ^ (0 : ℕ) else 0 : ℕ) : ℝ)
    simp [Fintype.card_unique]
  | succ d ih =>
    rcases i with ⟨b, i⟩
    rcases j with ⟨c, j⟩
    change (∑ a : Bool × Index d, _) =
      ((if (b, i) = (c, j) then 2 ^ (d + 1) else 0 : ℕ) : ℝ)
    cases b <;> cases c <;>
      simp [Fintype.sum_prod_type, Fintype.sum_bool, entry, Finset.sum_neg_distrib, ih,
        pow_succ, Nat.cast_mul, mul_neg, neg_mul, Prod.mk.injEq]
    all_goals (split_ifs <;> ring)

/-- Nonconstant columns are centered over all row labels. -/
theorem column_sum (d : ℕ) (a : Index d) (ha : a ≠ origin d) :
    ∑ i, entry d i a = 0 := by
  have h := row_inner d (origin d) a
  simp only [entry_origin, one_mul, if_neg (Ne.symm ha)] at h
  simpa only [entry_symm d a, Nat.cast_zero] using h

abbrev Column (d : ℕ) := {a : Index d // a ≠ origin d}
abbrev Coordinates (d : ℕ) := (Column d × Column d) × Bool

private theorem sum_columns (d : ℕ) (f : Index d → ℝ) :
    ∑ a : Column d, f a = (∑ a, f a) - f (origin d) := by
  have h := Fintype.sum_eq_add_sum_subtype_ne f (origin d)
  linarith

theorem card_column (d : ℕ) :
    (Fintype.card (Column d) : ℝ) = (2 ^ d : ℕ) - 1 := by
  simpa using sum_columns d (fun _ => (1 : ℝ))

@[simp] theorem card_coordinates (d : ℕ) :
    (Fintype.card (Coordinates d) : ℝ) = 2 * ((2 ^ d : ℕ) - 1 : ℝ) ^ 2 := by
  simp only [Coordinates, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul,
    Nat.cast_ofNat, card_column]
  ring

private theorem size_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < ((2 ^ d : ℕ) - 1 : ℝ) := by
  cases d with
  | zero => omega
  | succ n =>
    have hn : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
    have h : 2 ≤ (2 : ℕ) ^ (n + 1) := by rw [pow_succ]; omega
    have h' : (2 : ℝ) ≤ (2 ^ (n + 1) : ℕ) := by exact_mod_cast h
    linarith

noncomputable def halfDiff (d : ℕ) (i j : Index d) (a : Column d) : ℝ :=
  (entry d i a - entry d j a) / 2

theorem halfDiff_values (d : ℕ) (i j : Index d) (a : Column d) :
    halfDiff d i j a = 0 ∨ halfDiff d i j a = 1 ∨ halfDiff d i j a = -1 := by
  rcases entry_sign d i a with h | h <;> rcases entry_sign d j a with k | k <;>
    norm_num [halfDiff, h, k]

private theorem halfDiff_sq (d : ℕ) (i j : Index d) (a : Column d) :
    (halfDiff d i j a) ^ 2 = (1 - entry d i a * entry d j a) / 2 := by
  rcases entry_sign d i a with h | h <;> rcases entry_sign d j a with k | k <;>
    norm_num [halfDiff, h, k]

/-- Removing the constant column leaves every row-difference count unchanged. -/
theorem halfDiff_square_sum (d : ℕ) {i j : Index d} (hij : i ≠ j) :
    ∑ a : Column d, (halfDiff d i j a) ^ 2 = (2 ^ d : ℕ) / 2 := by
  simp_rw [halfDiff_sq]
  rw [← Finset.sum_div, Finset.sum_sub_distrib,
    sum_columns d (fun a => entry d i a * entry d j a)]
  simp [row_inner, hij, card_column]

/-- The exact integer number of differing nonconstant character columns. -/
theorem row_difference_count (d : ℕ) {i j : Index d} (hij : i ≠ j) :
    2 * (Finset.univ.filter (fun a : Column d => entry d i a ≠ entry d j a)).card =
      2 ^ d := by
  have he (a : Column d) : (halfDiff d i j a) ^ 2 =
      if entry d i a ≠ entry d j a then (1 : ℝ) else 0 := by
    rcases entry_sign d i a with h | h <;> rcases entry_sign d j a with k | k <;>
      norm_num [halfDiff, h, k]
  have h := halfDiff_square_sum d hij
  simp_rw [he] at h
  have h' : (∑ a : Column d, if entry d i a ≠ entry d j a then (1 : ℝ) else 0) =
      (Finset.univ.filter (fun a : Column d => entry d i a ≠ entry d j a)).card := by
    rw [← Finset.sum_filter]
    simp
  rw [h'] at h
  exact_mod_cast (show (2 : ℝ) *
    (Finset.univ.filter (fun a : Column d => entry d i a ≠ entry d j a)).card =
      (2 ^ d : ℕ) by linarith)

def sign : Bool → ℝ | false => 1 | true => -1

def coefficient (d : ℕ) (b : Bool) (i : Index d) (a : Coordinates d) : ℝ :=
  if b then sign a.2 * entry d i a.1.2 else entry d i a.1.1

theorem coefficient_sign (d : ℕ) (b : Bool) (i : Index d) (a : Coordinates d) :
    coefficient d b i a = 1 ∨ coefficient d b i a = -1 := by
  rcases a with ⟨⟨a, c⟩, e⟩
  rcases entry_sign d i a.val with ha | ha <;>
    rcases entry_sign d i c.val with hc | hc <;>
      cases b <;> cases e <;> simp [coefficient, sign, ha, hc]

theorem coefficient_sum (d : ℕ) (b : Bool) (a : Coordinates d) :
    ∑ i, coefficient d b i a = 0 := by
  cases b <;>
    simp [coefficient, ← Finset.mul_sum, column_sum d _ a.1.1.2,
      column_sum d _ a.1.2.2]

theorem coefficient_power_sum {p : ℝ} (d : ℕ) (b : Bool) (i : Index d) :
    ∑ a, |coefficient d b i a| ^ p = 2 * ((2 ^ d : ℕ) - 1 : ℝ) ^ 2 := by
  have h (a : Coordinates d) : |coefficient d b i a| ^ p = 1 := by
    rcases coefficient_sign d b i a with h | h <;> simp [h]
  simp [h]
  ring

theorem coefficient_square_sum (d : ℕ) (b : Bool) (i : Index d) :
    ∑ a, coefficient d b i a * coefficient d b i a =
      2 * ((2 ^ d : ℕ) - 1 : ℝ) ^ 2 := by
  have h := coefficient_power_sum (p := (2 : ℝ)) d b i
  simp only [Real.rpow_two, sq_abs] at h
  simpa only [pow_two] using h

theorem coefficient_cross_sum (d : ℕ) (i j : Index d) :
    ∑ a, coefficient d false i a * coefficient d true j a = 0 := by
  simp [coefficient, sign, Fintype.sum_prod_type, Fintype.sum_bool, mul_neg, Finset.sum_neg_distrib]

noncomputable def meanPower (p a b : ℝ) : ℝ :=
  (|a + b| ^ p + |a - b| ^ p) / 2

private theorem sign_pair_power (p a b x y : ℝ)
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    |a * x + b * y| ^ p + |a * x - b * y| ^ p = 2 * meanPower p a b := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    simp only [meanPower, mul_one, mul_neg_one, sub_neg_eq_add,
      show -a + b = -(a - b) by ring, show -a - b = -(a + b) by ring,
      show -a + -b = -(a + b) by ring, abs_neg] <;> ring

private theorem ternary_pair_power {p : ℝ} (hp : 0 < p) (a b x y : ℝ)
    (hx : x = 0 ∨ x = 1 ∨ x = -1) (hy : y = 0 ∨ y = 1 ∨ y = -1) :
    |a * x + b * y| ^ p + |a * x - b * y| ^ p =
      2 * (x ^ 2 * |a| ^ p + y ^ 2 * |b| ^ p +
        x ^ 2 * y ^ 2 * (meanPower p a b - |a| ^ p - |b| ^ p)) := by
  rcases hx with rfl | hx
  · rcases hy with rfl | rfl | rfl <;>
      simp [Real.zero_rpow hp.ne', meanPower] <;> ring
  rcases hy with rfl | hy
  · rcases hx with rfl | rfl <;>
      simp [Real.zero_rpow hp.ne', meanPower] <;> ring
  rw [sign_pair_power p a b x y hx hy]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> ring

/-- The sign coordinate averages the two mixed values exactly. -/
theorem coefficient_mix_power (d : ℕ) (p a b : ℝ) (i j : Index d) :
    ∑ k, |a * coefficient d false i k + b * coefficient d true j k| ^ p =
      2 * ((2 ^ d : ℕ) - 1 : ℝ) ^ 2 * meanPower p a b := by
  have he (x y : Column d) :
      (∑ e : Bool, |a * coefficient d false i ((x, y), e) +
        b * coefficient d true j ((x, y), e)| ^ p) = 2 * meanPower p a b := by
    simpa [coefficient, sign, Fintype.sum_bool, mul_assoc, add_comm, sub_eq_add_neg] using
      sign_pair_power p a b (entry d i x) (entry d j y)
        (entry_sign d i x) (entry_sign d j y)
  simp only [Fintype.sum_prod_type, he, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul, card_column]
  ring

/-- The two row-difference supports have product counts in the shared coordinates. -/
theorem half_difference_mix_power {p : ℝ} (hp : 0 < p) (d : ℕ)
    {i i' j j' : Index d} (hi : i ≠ i') (hj : j ≠ j') (a b : ℝ) :
    ∑ k : Coordinates d,
      |a * ((coefficient d false i k - coefficient d false i' k) / 2) +
        b * ((coefficient d true j k - coefficient d true j' k) / 2)| ^ p =
      2 * (((2 ^ d : ℕ) - 1 : ℝ) * ((2 ^ d : ℕ) / 2 : ℝ) *
        (|a| ^ p + |b| ^ p) + ((2 ^ d : ℕ) / 2 : ℝ) ^ 2 *
          (meanPower p a b - |a| ^ p - |b| ^ p)) := by
  have he (x y : Column d) :
      (∑ e : Bool,
        |a * ((coefficient d false i ((x, y), e) -
          coefficient d false i' ((x, y), e)) / 2) +
        b * ((coefficient d true j ((x, y), e) -
          coefficient d true j' ((x, y), e)) / 2)| ^ p) =
        2 * ((halfDiff d i i' x) ^ 2 * |a| ^ p +
          (halfDiff d j j' y) ^ 2 * |b| ^ p +
          (halfDiff d i i' x) ^ 2 * (halfDiff d j j' y) ^ 2 *
            (meanPower p a b - |a| ^ p - |b| ^ p)) := by
    simp only [Fintype.sum_bool, coefficient, sign, if_true, if_false, one_mul,
      neg_one_mul]
    change |a * halfDiff d i i' x +
      b * ((-entry d j y - -entry d j' y) / 2)| ^ p +
        |a * halfDiff d i i' x + b * halfDiff d j j' y| ^ p = _
    rw [show (-entry d j y - -entry d j' y) / 2 = -halfDiff d j j' y by
      unfold halfDiff; ring,
      show a * halfDiff d i i' x + b * (-halfDiff d j j' y) =
        a * halfDiff d i i' x - b * halfDiff d j j' y by ring, add_comm]
    exact ternary_pair_power hp a b (halfDiff d i i' x) (halfDiff d j j' y)
      (halfDiff_values d i i' x) (halfDiff_values d j j' y)
  simp only [Fintype.sum_prod_type, he]
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [halfDiff_square_sum d hi, halfDiff_square_sum d hj]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_column]
  have hprod :
      (∑ x : Column d, ∑ y : Column d,
        (halfDiff d i i' x) ^ 2 * (halfDiff d j j' y) ^ 2) = ((2 ^ d : ℕ) / 2 : ℝ) ^ 2 := by
    simp_rw [← Finset.mul_sum, halfDiff_square_sum d hj, ← Finset.sum_mul,
      halfDiff_square_sum d hi, pow_two]
  ring_nf
  rw [hprod]
  ring

private theorem row_sub_power_sum {p : ℝ} (hp : 0 < p) (d : ℕ)
    {i j : Index d} (hij : i ≠ j) :
    ∑ a : Column d, |entry d i a - entry d j a| ^ p =
      (2 : ℝ) ^ p * ((2 ^ d : ℕ) / 2 : ℝ) := by
  have he (a : Column d) :
      |entry d i a - entry d j a| ^ p = (2 : ℝ) ^ p * (halfDiff d i j a) ^ 2 := by
    rcases entry_sign d i a with h | h <;> rcases entry_sign d j a with k | k <;>
      norm_num [halfDiff, h, k, Real.zero_rpow hp.ne']
  simp_rw [he]
  rw [← Finset.mul_sum, halfDiff_square_sum d hij]

theorem coefficient_sub_power {p : ℝ} (hp : 0 < p) (d : ℕ) (b : Bool)
    {i j : Index d} (hij : i ≠ j) :
    ∑ a, |coefficient d b i a - coefficient d b j a| ^ p =
      (2 : ℝ) ^ p * (2 ^ d : ℕ) * ((2 ^ d : ℕ) - 1 : ℝ) := by
  have hn (x y : ℝ) : |-x - -y| = |x - y| := by
    rw [show -x - -y = -(x - y) by ring, abs_neg]
  cases b <;>
    simp only [coefficient, sign, Bool.false_eq_true, if_false, if_true,
      Fintype.sum_prod_type, Fintype.sum_bool, one_mul, neg_one_mul, hn,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      row_sub_power_sum hp d hij, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Fintype.card_bool, Nat.cast_ofNat, card_column] <;> ring

noncomputable def order (d : ℕ) : ℝ := (2 ^ d : ℕ)
noncomputable def support (d : ℕ) : ℝ := 2 * (order d - 1) ^ 2
noncomputable def scale (p : ℝ) (d : ℕ) : ℝ :=
  (order d * (order d - 1)) ^ (-(1 / p))
noncomputable def radius (p : ℝ) (d : ℕ) : ℝ :=
  scale p d * (support d) ^ (1 / p)

private theorem order_ge_two {d : ℕ} (hd : 1 ≤ d) : 2 ≤ order d := by
  have h := size_pos hd
  have hn : 1 < (2 : ℕ) ^ d := by
    exact_mod_cast (show (1 : ℝ) < (2 ^ d : ℕ) by linarith)
  unfold order
  exact_mod_cast (show 2 ≤ (2 : ℕ) ^ d by omega)

private theorem support_pos {d : ℕ} (hd : 1 ≤ d) : 0 < support d := by
  have h := size_pos hd
  exact mul_pos (by norm_num) (sq_pos_of_pos h)

private theorem scale_pos (p : ℝ) {d : ℕ} (hd : 1 ≤ d) : 0 < scale p d := by
  have h := order_ge_two hd
  exact Real.rpow_pos_of_pos (mul_pos (by linarith) (by linarith)) _

theorem scale_power {p : ℝ} (hp : 0 < p) {d : ℕ} (hd : 1 ≤ d) :
    (scale p d) ^ p = (order d * (order d - 1))⁻¹ := by
  have h := order_ge_two hd
  unfold scale
  rw [← Real.rpow_mul (mul_nonneg (by linarith) (by linarith) : 0 ≤ order d * (order d - 1))]
  rw [show -(1 / p) * p = -1 by field_simp [hp.ne']]
  exact Real.rpow_neg_one _

theorem radius_eq {p : ℝ} {d : ℕ} (hd : 1 ≤ d) :
    radius p d = (2 - 2 / order d) ^ (1 / p) := by
  have hr := order_ge_two hd
  have hR : 0 < order d * (order d - 1) := mul_pos (by linarith) (by linarith)
  unfold radius scale
  rw [Real.rpow_neg hR.le]
  calc
    _ = (support d) ^ (1 / p) / (order d * (order d - 1)) ^ (1 / p) := by ring
    _ = (support d / (order d * (order d - 1))) ^ (1 / p) :=
      (Real.div_rpow (support_pos hd).le hR.le (1 / p)).symm
    _ = _ := by
      congr 1
      unfold support
      field_simp [ne_of_gt (show 0 < order d by linarith),
        ne_of_gt (show 0 < order d - 1 by linarith)]
      <;> ring

variable {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

noncomputable def rawSite (d : ℕ) (b : Bool) (i : Index d) : Space p (Coordinates d) :=
  WithLp.toLp (ENNReal.ofReal p) (coefficient d b i)

noncomputable def site (d : ℕ) (b : Bool) (i : Index d) : Space p (Coordinates d) :=
  scale p d • rawSite d b i

theorem rawSite_norm (hp : 0 < p) (d : ℕ) (b : Bool) (i : Index d) :
    ‖rawSite (p := p) d b i‖ = (support d) ^ (1 / p) := by
  have hp' : 0 < (ENNReal.ofReal p).toReal := by
    simpa [ENNReal.toReal_ofReal hp.le] using hp
  rw [PiLp.norm_eq_sum hp']
  simpa [rawSite, ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs, support, order]
    using congrArg (fun x : ℝ => x ^ (1 / p)) (coefficient_power_sum (p := p) d b i)

theorem site_norm (hp : 0 < p) {d : ℕ} (hd : 1 ≤ d) (b : Bool) (i : Index d) :
    ‖site (p := p) d b i‖ = radius p d := by
  rw [site, norm_smul, Real.norm_eq_abs, abs_of_pos (scale_pos p hd),
    rawSite_norm hp]
  <;> rfl

theorem site_diameter (hp : 0 < p) {d : ℕ} (hd : 1 ≤ d)
    (b : Bool) (i j : Index d) : ‖site (p := p) d b i - site d b j‖ ≤ 2 := by
  by_cases hij : i = j
  · subst j; simp
  have hs := scale_pos p hd
  have hr := order_ge_two hd
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (by norm_num) hp).mp
  rw [← sum_power_eq_norm_power hp]
  have he (a : Coordinates d) :
      |(site (p := p) d b i - site d b j : Space p (Coordinates d)) a| ^ p =
        (scale p d) ^ p * |coefficient d b i a - coefficient d b j a| ^ p := by
    simp [site, rawSite, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      ← mul_sub, abs_mul, abs_of_pos hs]
    exact Real.mul_rpow hs.le (abs_nonneg _)
  simp_rw [he]
  rw [← Finset.mul_sum, coefficient_sub_power hp d b hij, scale_power hp hd]
  change (order d * (order d - 1))⁻¹ * ((2 : ℝ) ^ p * order d * (order d - 1)) ≤ _
  exact le_of_eq (by
    field_simp [ne_of_gt (show 0 < order d by linarith),
      ne_of_gt (show 0 < order d - 1 by linarith)]
    <;> ring)

theorem site_mix_power (hp : 0 < p) {d : ℕ} (hd : 1 ≤ d)
    (i j : Index d) (a b : ℝ) :
    ‖a • site (p := p) d false i + b • site d true j‖ ^ p =
      (2 - 2 / order d) * meanPower p a b := by
  have hs := scale_pos p hd
  have hr := order_ge_two hd
  rw [← sum_power_eq_norm_power hp]
  have he (k : Coordinates d) :
      |(a • site (p := p) d false i + b • site d true j : Space p (Coordinates d)) k| ^ p =
        (scale p d) ^ p *
          |a * coefficient d false i k + b * coefficient d true j k| ^ p := by
    simp only [site, rawSite, PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply,
      smul_eq_mul]
    rw [show a * (scale p d * coefficient d false i k) +
      b * (scale p d * coefficient d true j k) =
      scale p d * (a * coefficient d false i k + b * coefficient d true j k) by ring,
      abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), abs_of_pos hs]
  simp_rw [he]
  rw [← Finset.mul_sum, coefficient_mix_power, scale_power hp hd]
  change (order d * (order d - 1))⁻¹ *
    (2 * (order d - 1) ^ 2 * meanPower p a b) = _
  field_simp [ne_of_gt (show 0 < order d by linarith),
    ne_of_gt (show 0 < order d - 1 by linarith)]
  <;> ring

theorem site_difference_mix_power (hp : 0 < p) {d : ℕ} (hd : 1 ≤ d)
    {i i' j j' : Index d} (hi : i ≠ i') (hj : j ≠ j') (a b : ℝ) :
    ‖a • site (p := p) d false i + b • site d true j -
      (a • site d false i' + b • site d true j')‖ ^ p =
      (2 : ℝ) ^ p *
        ((1 - order d / (2 * (order d - 1))) * (|a| ^ p + |b| ^ p) +
          order d / (2 * (order d - 1)) * meanPower p a b) := by
  have hs := scale_pos p hd
  have hr := order_ge_two hd
  rw [← sum_power_eq_norm_power hp]
  have he (k : Coordinates d) :
      |(a • site (p := p) d false i + b • site d true j -
        (a • site d false i' + b • site d true j') : Space p (Coordinates d)) k| ^ p =
        (2 * scale p d) ^ p *
          |a * ((coefficient d false i k - coefficient d false i' k) / 2) +
            b * ((coefficient d true j k - coefficient d true j' k) / 2)| ^ p := by
    simp only [site, rawSite, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.toLp_apply, smul_eq_mul]
    rw [show a * (scale p d * coefficient d false i k) +
      b * (scale p d * coefficient d true j k) -
      (a * (scale p d * coefficient d false i' k) +
        b * (scale p d * coefficient d true j' k)) =
      (2 * scale p d) * (a * ((coefficient d false i k - coefficient d false i' k) / 2) +
        b * ((coefficient d true j k - coefficient d true j' k) / 2)) by ring,
      abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
      abs_of_pos (mul_pos (by norm_num) hs)]
  simp_rw [he]
  rw [← Finset.mul_sum, half_difference_mix_power hp d hi hj,
    Real.mul_rpow (by norm_num) hs.le, scale_power hp hd]
  change (2 : ℝ) ^ p * (order d * (order d - 1))⁻¹ *
    (2 * ((order d - 1) * (order d / 2) * (|a| ^ p + |b| ^ p) +
      (order d / 2) ^ 2 * (meanPower p a b - |a| ^ p - |b| ^ p))) = _
  field_simp [ne_of_gt (show 0 < order d by linarith),
    ne_of_gt (show 0 < order d - 1 by linarith)]
  <;> ring

variable {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]

noncomputable def dual (q : ℝ) (d : ℕ) (b : Bool) (i : Index d) :
    PinnedFlow.Dual (Space p (Coordinates d)) :=
  (support d) ^ (-(1 / q)) • coordinateDual (coefficient d b i)

theorem dual_sum (q : ℝ) (d : ℕ) (b : Bool) :
    ∑ i, dual (p := p) q d b i = 0 := by
  ext v
  simp only [ContinuousLinearMap.sum_apply, dual, ContinuousLinearMap.smul_apply,
    smul_eq_mul, coordinateDual_apply, ContinuousLinearMap.zero_apply]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, coefficient_sum, zero_mul]
  simp

theorem dual_norm_le (hpq : p.HolderConjugate q) {d : ℕ} (hd : 1 ≤ d)
    (b : Bool) (i : Index d) : ‖dual (p := p) q d b i‖ ≤ 1 := by
  have hD := support_pos hd
  have hw := Real.rpow_pos_of_pos hD (-(1 / q))
  rw [dual, norm_smul, Real.norm_eq_abs, abs_of_pos hw]
  calc
    _ ≤ (support d) ^ (-(1 / q)) * ‖rawSite (p := q) d b i‖ :=
      mul_le_mul_of_nonneg_left (coordinateDual_norm_le hpq _) hw.le
    _ = 1 := by
      rw [rawSite_norm hpq.symm.pos, ← Real.rpow_add hD]
      simp

theorem dual_contact (hpq : p.HolderConjugate q) {d : ℕ} (hd : 1 ≤ d)
    (b : Bool) (i : Index d) :
    dual (p := p) q d b i (site d b i) = radius p d := by
  have hD := support_pos hd
  have he : -(1 / q) + 1 = 1 / p := by
    have h := hpq.one_div_add_one_div
    linarith
  simp only [dual, ContinuousLinearMap.smul_apply, smul_eq_mul, site,
    map_smul, coordinateDual_apply, rawSite, PiLp.toLp_apply,
    ← Finset.mul_sum, ← Finset.sum_mul]
  rw [coefficient_square_sum]
  change scale p d * ((support d) ^ (-(1 / q)) * support d) = radius p d
  calc
    _ = scale p d * ((support d) ^ (-(1 / q)) * (support d) ^ (1 : ℝ)) := by
      rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hD, he]; rfl

theorem dual_cross (q : ℝ) (d : ℕ) (i j : Index d) :
    dual (p := p) q d false i (site d true j) = 0 ∧
      dual (p := p) q d true j (site d false i) = 0 := by
  have hrev : ∑ a, coefficient d true j a * coefficient d false i a = 0 := by
    simpa only [mul_comm] using coefficient_cross_sum d i j
  constructor <;>
    simp only [dual, ContinuousLinearMap.smul_apply, smul_eq_mul, site,
      map_smul, coordinateDual_apply, rawSite, PiLp.toLp_apply,
      ← Finset.mul_sum, ← Finset.sum_mul]
  · rw [coefficient_cross_sum]; simp
  · rw [hrev]; simp

theorem dual_mix_norm_le (hpq : p.HolderConjugate q) {d : ℕ} (hd : 1 ≤ d)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (i j : Index d) :
    ‖dual (p := p) q d true j + t • dual q d false i‖ ≤ overlapSpoke q t := by
  let c := fun a => t * coefficient d false i a + coefficient d true j a
  have he : dual (p := p) q d true j + t • dual q d false i =
      (support d) ^ (-(1 / q)) • coordinateDual (p := p) c := by
    ext v
    simp only [dual, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      coordinateDual_apply, smul_eq_mul, c, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
    ring
  have hD := support_pos hd
  have hw := Real.rpow_pos_of_pos hD (-(1 / q))
  have hq : 0 < (ENNReal.ofReal q).toReal := by
    simpa [ENNReal.toReal_ofReal hpq.symm.pos.le] using hpq.symm.pos
  have hc : (∑ a, |c a| ^ q) = support d * meanPower q t 1 := by
    simpa only [c, one_mul, support, order] using coefficient_mix_power d q t 1 i j
  have hmean : meanPower q t 1 = ((1 + t) ^ q + (1 - t) ^ q) / 2 := by
    rw [meanPower, abs_sub_comm t 1]
    rw [abs_of_nonneg (by linarith : 0 ≤ t + 1),
      abs_of_nonneg (by linarith : 0 ≤ 1 - t), add_comm t 1]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hw]
  calc
    _ ≤ (support d) ^ (-(1 / q)) *
        ‖(WithLp.toLp (ENNReal.ofReal q) c : Space q (Coordinates d))‖ :=
      mul_le_mul_of_nonneg_left (coordinateDual_norm_le hpq c) hw.le
    _ = overlapSpoke q t := by
      rw [PiLp.norm_eq_sum hq]
      simp only [ENNReal.toReal_ofReal hpq.symm.pos.le, Real.norm_eq_abs, PiLp.toLp_apply]
      change (support d) ^ (-(1 / q)) * (∑ a, |c a| ^ q) ^ (1 / q) = _
      rw [hc, hmean]
      change (support d) ^ (-(1 / q)) *
        (support d * (((1 + t) ^ q + (1 - t) ^ q) / 2)) ^ (1 / q) = _
      rw [Real.mul_rpow hD.le (by positivity), ← mul_assoc, ← Real.rpow_add hD]
      simp [overlapSpoke]

noncomputable def crossPower (p δ : ℝ) : ℝ :=
  (1 - δ) * ((13 / 20 : ℝ) ^ p + (57 / 100 : ℝ) ^ p) +
    δ * (((61 / 50 : ℝ) ^ p + (2 / 25 : ℝ) ^ p) / 2)

/-- The finite support fraction is retained throughout exponent interpolation. -/
theorem crossPower_lt_one {p δ : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2)
    (hδ : 1 / 2 ≤ δ) (hδ1 : δ ≤ 1) : crossPower p δ < 1 := by
  have h1 := convexOn_rpow_left (by norm_num : (0 : ℝ) < 13 / 20)
  have h2 := convexOn_rpow_left (by norm_num : (0 : ℝ) < 57 / 100)
  have h3 := convexOn_rpow_left (by norm_num : (0 : ℝ) < 61 / 50)
  have h4 := convexOn_rpow_left (by norm_num : (0 : ℝ) < 2 / 25)
  have ha := ConvexOn.smul (by linarith : 0 ≤ 1 - δ) (h1.add h2)
  have hb := ConvexOn.smul (by linarith : 0 ≤ δ / 2) (h3.add h4)
  have hc : ConvexOn ℝ Set.univ (fun e => crossPower e δ) := by
    convert ha.add hb using 1
    ext e
    simp only [crossPower, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h := hc.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (2 : ℝ))
    (show 0 ≤ 2 - p by linarith) (show 0 ≤ p - 1 by linarith)
    (show (2 - p) + (p - 1) = 1 by ring)
  rw [show (2 - p) • (1 : ℝ) + (p - 1) • (2 : ℝ) = p by
    simp only [smul_eq_mul]; ring] at h
  have hv1 : crossPower 1 δ ≤ 187 / 200 := by
    norm_num [crossPower]
    linarith
  have hv2 : crossPower 2 δ = 3737 / 5000 := by
    norm_num [crossPower, Real.rpow_two]
    ring
  simp only [smul_eq_mul, hv2] at h
  nlinarith [mul_le_mul_of_nonneg_left hv1 (show 0 ≤ 2 - p by linarith)]

/-- All four local gain budgets hold in the original finite ell-p space. -/
theorem gain_bounds (hp : 0 < p) (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    {d : ℕ} (hd : 1 ≤ d) :
    GainBounds
      (fun a : Index d × Index d => (13 / 20 : ℝ) • site (p := p) d false a.1 +
        (57 / 100 : ℝ) • site d true a.2)
      (fun a : Index d × Index d => (27 / 25 : ℝ) • site (p := p) d false a.1 +
        site d true a.2) := by
  let x := site (p := p) d false
  let u := site (p := p) d true
  have hr := order_ge_two hd
  have hc : 0 < order d - 1 := by linarith
  have hδ : 1 / 2 ≤ order d / (2 * (order d - 1)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have hδ1 : order d / (2 * (order d - 1)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hdiam := site_diameter (p := p) hp hd
  constructor
  · intro a b hab
    change ‖(13 / 20 : ℝ) • x a.1 + (57 / 100 : ℝ) • u a.2 -
      ((13 / 20 : ℝ) • x b.1 + (57 / 100 : ℝ) • u b.2)‖ ≤ 2
    by_cases hj : a.2 = b.2
    · rw [show (13 / 20 : ℝ) • x a.1 + (57 / 100 : ℝ) • u a.2 -
        ((13 / 20 : ℝ) • x b.1 + (57 / 100 : ℝ) • u b.2) =
        (13 / 20 : ℝ) • (x a.1 - x b.1) by rw [hj]; module,
        norm_smul, Real.norm_eq_abs]
      norm_num
      linarith [hdiam false a.1 b.1]
    · apply (Real.rpow_le_rpow_iff (norm_nonneg _) (by norm_num) hp).mp
      change ‖(13 / 20 : ℝ) • site d false a.1 + (57 / 100 : ℝ) • site d true a.2 -
        ((13 / 20 : ℝ) • site d false b.1 + (57 / 100 : ℝ) • site d true b.2)‖ ^ p ≤ _
      rw [site_difference_mix_power hp hd hab hj]
      norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 13 / 20),
        abs_of_pos (by norm_num : (0 : ℝ) < 57 / 100)]
      have hmean : meanPower p (13 / 20) (57 / 100) =
          (((61 / 50 : ℝ) ^ p + (2 / 25 : ℝ) ^ p) / 2) := by
        norm_num [meanPower]
      rw [hmean]
      exact (mul_le_mul_of_nonneg_left (crossPower_lt_one hp1 hp2 hδ hδ1).le
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p)).trans_eq (mul_one _)
  · intro a b hab
    change ‖(27 / 25 : ℝ) • x a.1 + u a.2 -
      ((27 / 25 : ℝ) • x b.1 + u b.2)‖ ≤ 2
    rw [show (27 / 25 : ℝ) • x a.1 + u a.2 -
      ((27 / 25 : ℝ) • x b.1 + u b.2) = u a.2 - u b.2 by rw [hab]; module]
    exact hdiam true _ _
  · intro a b hab
    change ‖(13 / 20 : ℝ) • x a.1 + (57 / 100 : ℝ) • u a.2 -
      ((13 / 20 : ℝ) • x b.1 + (57 / 100 : ℝ) • u b.2) -
      (1 / 2 : ℝ) • ((27 / 25 : ℝ) • x a.1 + u a.2 -
        ((27 / 25 : ℝ) • x b.1 + u b.2))‖ ≤ 1
    rw [show (13 / 20 : ℝ) • x a.1 + (57 / 100 : ℝ) • u a.2 -
      ((13 / 20 : ℝ) • x b.1 + (57 / 100 : ℝ) • u b.2) -
      (1 / 2 : ℝ) • ((27 / 25 : ℝ) • x a.1 + u a.2 -
        ((27 / 25 : ℝ) • x b.1 + u b.2)) =
      (7 / 100 : ℝ) • (u a.2 - u b.2) by rw [hab]; module,
      norm_smul, Real.norm_eq_abs]
    norm_num
    linarith [hdiam true a.2 b.2]
  · intro a
    change ‖(27 / 25 : ℝ) • x a.1 + u a.2 -
      ((13 / 20 : ℝ) • x a.1 + (57 / 100 : ℝ) • u a.2)‖ ≤ 1
    rw [show (27 / 25 : ℝ) • x a.1 + u a.2 -
      ((13 / 20 : ℝ) • x a.1 + (57 / 100 : ℝ) • u a.2) =
      (43 / 100 : ℝ) • x a.1 + (43 / 100 : ℝ) • u a.2 by module]
    apply (Real.rpow_le_rpow_iff (norm_nonneg _) (by norm_num) hp).mp
    change ‖(43 / 100 : ℝ) • site d false a.1 + (43 / 100 : ℝ) • site d true a.2‖ ^ p ≤ _
    rw [site_mix_power hp hd]
    have he : meanPower p (43 / 100) (43 / 100) = (43 / 50 : ℝ) ^ p / 2 := by
      norm_num [meanPower, Real.zero_rpow hp.ne']
    rw [he, Real.one_rpow]
    have hb : 0 ≤ 2 / order d := div_nonneg (by norm_num) (by linarith)
    have hv := overlap_displacement_budget hp
    have hn := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 43 / 50) p
    nlinarith

/-- The actual power-of-two list sizes, rather than unrestricted real sizes, suffice. -/
theorem radius_tendsto (p : ℝ) :
    Tendsto (fun n : ℕ => radius p (n + 1)) atTop (𝓝 ((2 : ℝ) ^ (1 / p))) := by
  have hpow : Tendsto (fun n : ℕ => (2 : ℕ) ^ (n + 1)) atTop atTop :=
    (tendsto_add_atTop_iff_nat 1).2
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℕ)))
  have h0 : Tendsto (fun n : ℕ => 2 / order (n + 1)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 2).comp hpow
  have hl := (tendsto_const_nhds.sub h0).rpow_const
    (Or.inl (show (2 : ℝ) - 0 ≠ 0 by norm_num)) (p := 1 / p)
  convert hl using 1
  · funext n
    exact radius_eq (by omega : 1 ≤ n + 1)
  · simp

theorem exists_scalar_crossing (p q : ℝ) :
    ∃ (d : ℕ) (t : ℝ), 1 ≤ d ∧ 0 < t ∧ t < 1 ∧
      (2 : ℝ) ^ (1 / p) * (overlapSpoke q t + t) <
        radius p d * (1 + t * (27 / 25 : ℝ)) := by
  obtain ⟨t, ht, ht1, hgap⟩ := exists_overlap_transfer
    (q := q) (show (1 : ℝ) < 27 / 25 by norm_num)
  have hA : 0 < overlapSpoke q t + t :=
    add_pos_of_nonneg_of_pos (by unfold overlapSpoke; exact Real.rpow_nonneg (by positivity) _) ht
  obtain ⟨n, hn⟩ := exists_finite_radius (radius_tendsto p)
    (Real.rpow_pos_of_pos (by norm_num) _) hA hgap
  exact ⟨n + 1, t, by omega, ht, ht1, (lt_div_iff₀ hA).mp hn⟩

theorem lower_jung_exponent (hp2 : p ≤ 2) (hpq : p.HolderConjugate q) :
    1 / min p q = 1 / p := by
  have hq : p ≤ q := by
    rw [hpq.conjugate_eq]
    apply (le_div_iff₀ hpq.sub_one_pos).mpr
    nlinarith [mul_nonneg hpq.pos.le (sub_nonneg.mpr hp2)]
  rw [min_eq_left hq]

/-- A genuine finite two-level graph and supported dual flow cross the lower-exponent
Jung threshold. A strict positive transfer is chosen first, followed by a
finite power-of-two contact list. -/
theorem exists_strict_flow (hp2 : p ≤ 2) (hpq : p.HolderConjugate q) :
    ∃ (d : ℕ) (t : ℝ),
      let x := site (p := p) d false
      let u := site (p := p) d true
      let f := dual (p := p) q d false
      let h := dual (p := p) q d true
      let g := gain
        (fun a => (13 / 20 : ℝ) • x a.1 + (57 / 100 : ℝ) • u a.2)
        (fun a => (27 / 25 : ℝ) • x a.1 + u a.2)
      1 ≤ d ∧ 0 < t ∧ t < 1 ∧
        (∀ a b : Index d × Index d, ‖g (.inl a) (.inl b)‖ ≤ 1) ∧
        (∀ a b c, ChordalResidualExtension.Triangle (graph (Index d) (Index d)) a b c →
          ‖ChordalResidualExtension.holonomy g a b c‖ ≤ 1) ∧
        (∀ v : Option (Index d), PinnedFlow.divergence (flow f h t) (.inr v) = 0) ∧
        0 < PinnedFlow.mass (flow f h t) ∧
        (2 : ℝ) ^ (1 / min p q) <
          PinnedFlow.pairing (flow f h t) g / PinnedFlow.mass (flow f h t) := by
  obtain ⟨d, t, hd, ht, ht1, hstrict⟩ := exists_scalar_crossing p q
  have hH : 0 < radius p d :=
    mul_pos (scale_pos p hd) (Real.rpow_pos_of_pos (support_pos hd) _)
  have hmixpos (i j : Index d) :
      0 < ‖dual (p := p) q d true j + t • dual q d false i‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have he := congrArg (fun F : PinnedFlow.Dual (Space p (Coordinates d)) =>
      F (site d true j)) hz
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.zero_apply, smul_eq_mul] at he
    rw [dual_contact hpq hd true j, (dual_cross (p := p) q d i j).1,
      mul_zero, add_zero] at he
    linarith
  have hM := flow_mass_pos (dual (p := p) q d false) (dual (p := p) q d true) hmixpos
  have hgain := gain_bounds hpq.pos hpq.lt.le hp2 hd
  refine ⟨d, t, hd, ht, ht1, ?_, ?_, ?_, hM, ?_⟩
  · exact gain_old_edge_cap hgain
  · exact gain_triangle_cap hgain
  · exact flow_fresh_balance _ _ t (dual_sum q d false) (dual_sum q d true)
  · rw [lower_jung_exponent hp2 hpq]
    apply (lt_div_iff₀ hM).mpr
    apply strict_flow_comparison _ _ _ _ ht.le (Real.rpow_nonneg (by norm_num) _)
      (dual_contact hpq hd false) (dual_contact hpq hd true)
      (fun i j => (dual_cross (p := p) q d i j).1)
      (fun i j => (dual_cross (p := p) q d i j).2)
      (dual_norm_le hpq hd false)
      (fun i j => dual_mix_norm_le hpq hd ht.le ht1.le i j)
    exact hstrict

end SimpleGraph.PinnedLp.Walsh
