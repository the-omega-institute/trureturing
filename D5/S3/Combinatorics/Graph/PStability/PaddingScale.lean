/- GID: D5/S3/Combinatorics/Graph/PStability/PaddingScale
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/PStability/PaddingScale
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Padding rescaling and the unrestricted P-stability quantifier reversal. -/

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The numerical and quantifier core of the unrestricted P-stability refutation.
The graph inputs are the fixed-label padding identity, the half-graph exponential
lower bound, and the normalized inequalities of Theorem 6.2(a,c).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PStablePaddingScale

open Filter Asymptotics
open scoped BigOperators

/-- Theorem 6.2(a,c) after division by the positive realization count. The ratios
use distinct perturbed labels throughout. -/
structure AppendixBounds (n up down mixed : ℝ) : Prop where
  up_nonneg : 0 ≤ up
  down_nonneg : 0 ≤ down
  sameSign : max up down ≤ n ^ 2 * (mixed + 1)
  mixedSign : mixed ≤ (n ^ 4 + n ^ 2) * min up down

/-- Inputs for graphic sequences. The two arguments of `pad` are the half-graph
index and the number of prescribed universal vertices. -/
structure HalfGraphPadding {α : Type*} (length : α → ℕ) (up down mixed : α → ℝ) where
  sourceRatio : ℕ → ℝ
  pad : ℕ → ℕ → α
  length_pad : ∀ m, 2 ≤ m → ∀ t, length (pad m t) = 2 * m + t
  up_pad : ∀ m, 2 ≤ m → ∀ t, up (pad m t) = sourceRatio m
  halfGraph_lower : ∀ m, 2 ≤ m → (2 : ℝ) ^ (m - 2) ≤ sourceRatio m
  appendix : ∀ m, 2 ≤ m → ∀ t,
    AppendixBounds (length (pad m t) : ℝ) (up (pad m t)) (down (pad m t)) (mixed (pad m t))

/-- The carrier can be taken to contain exactly the graphic degree sequences. -/
def PStable {α : Type*} (length : α → ℕ) (down : α → ℝ) (family : Set α) : Prop :=
  ∃ q : Polynomial ℝ, ∀ D ∈ family, down D ≤ q.eval (length D : ℝ)

/-- Conjecture 6.1 for arbitrary families on the graphic carrier. -/
def UniversalBound {α : Type*} (length : α → ℕ) (down : α → ℝ) : Prop :=
  ∃ p : Polynomial ℝ, ∀ family : Set α, PStable length down family →
    {D | D ∈ family ∧ p.eval (length D : ℝ) < down D}.Finite

private theorem eventually_power_le_halfGraph (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, ((2 * m : ℕ) : ℝ) ^ k ≤ (2 : ℝ) ^ (m - 2) := by
  have little : (fun m : ℕ => (4 * (2 : ℝ) ^ k) * (m : ℝ) ^ k) =o[atTop]
      (fun m : ℕ => (2 : ℝ) ^ m) :=
    (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k
      (by norm_num : (1 : ℝ) < 2)).const_mul_left (4 * (2 : ℝ) ^ k)
  filter_upwards [little.def (c := 1) one_pos, eventually_ge_atTop (2 : ℕ)] with m h hm
  have exp_eq : (2 : ℝ) ^ m = 4 * 2 ^ (m - 2) := by
    calc
      (2 : ℝ) ^ m = 2 ^ ((m - 2) + 2) := congrArg (fun j : ℕ => (2 : ℝ) ^ j)
        (Nat.sub_add_cancel hm).symm
      _ = 4 * 2 ^ (m - 2) := by rw [pow_add]; ring
  simp only [one_mul, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤
    4 * 2 ^ k * (m : ℝ) ^ k by positivity),
    exp_eq, abs_of_nonneg (show (0 : ℝ) ≤ 4 * 2 ^ (m - 2) by positivity)] at h
  push_cast
  rw [mul_pow]
  linarith only [h]

private noncomputable def paddedLength (k : ℕ) (r : ℝ) : ℕ :=
  ⌈r ^ ((k : ℝ)⁻¹)⌉₊

private theorem paddedLength_bounds {k m : ℕ} {r : ℝ} (hk : k ≠ 0) (hm : 2 ≤ m)
    (hr : ((2 * m : ℕ) : ℝ) ^ k ≤ r) :
    2 * m ≤ paddedLength k r ∧ r ≤ (paddedLength k r : ℝ) ^ k ∧
      (paddedLength k r : ℝ) ^ k ≤ (2 : ℝ) ^ k * r := by
  have hsize : (1 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ 2 * m by omega)
  have hr0 : 0 ≤ r := (pow_nonneg (by positivity) _).trans hr
  let root := r ^ ((k : ℝ)⁻¹)
  have root_nonneg : 0 ≤ root := Real.rpow_nonneg hr0 _
  have root_pow : root ^ k = r := by
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    dsimp [root]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0, inv_mul_cancel₀ hk', Real.rpow_one]
  have size_le_root : ((2 * m : ℕ) : ℝ) ≤ root :=
    (pow_le_pow_iff_left₀ (by positivity) root_nonneg hk).1 (root_pow ▸ hr)
  have root_le_ceil : root ≤ (paddedLength k r : ℝ) := Nat.le_ceil root
  have ceil_le_two_mul : (paddedLength k r : ℝ) ≤ 2 * root := by
    have ceil_lt : (paddedLength k r : ℝ) < root + 1 := Nat.ceil_lt_add_one root_nonneg
    linarith only [ceil_lt, hsize.trans size_le_root]
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast size_le_root.trans root_le_ceil
  · calc
      r = root ^ k := root_pow.symm
      _ ≤ (paddedLength k r : ℝ) ^ k := pow_le_pow_left₀ root_nonneg root_le_ceil _
  · calc
      (paddedLength k r : ℝ) ^ k ≤ (2 * root) ^ k :=
        pow_le_pow_left₀ (by positivity) ceil_le_two_mul _
      _ = (2 : ℝ) ^ k * r := by rw [mul_pow, root_pow]

private theorem appendix_transfer {x up down mixed : ℝ} (hx : 1 ≤ x)
    (h : AppendixBounds x up down mixed) :
    up ≤ x ^ 6 * (2 * down + 1) ∧ down ≤ x ^ 6 * (2 * up + 1) := by
  have power_le : x ^ 4 + x ^ 2 ≤ 2 * x ^ 4 := by
    linarith only [pow_le_pow_right₀ hx (show 2 ≤ 4 by decide)]
  have squared_le : x ^ 2 ≤ x ^ 6 := pow_le_pow_right₀ hx (by decide)
  have transfer (a b : ℝ) (ha : a ≤ max up down) (hb : min up down ≤ b) (hb0 : 0 ≤ b) :
      a ≤ x ^ 6 * (2 * b + 1) := by
    calc
      a ≤ x ^ 2 * (mixed + 1) := ha.trans h.sameSign
      _ ≤ x ^ 2 * ((x ^ 4 + x ^ 2) * b + 1) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add (h.mixedSign.trans (mul_le_mul_of_nonneg_left hb (by positivity))) le_rfl)
          (sq_nonneg x)
      _ ≤ x ^ 2 * ((2 * x ^ 4) * b + 1) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right power_le hb0) le_rfl) (sq_nonneg x)
      _ = (2 * x ^ 6) * b + x ^ 2 := by ring
      _ ≤ x ^ 6 * (2 * b + 1) := by linarith only [squared_le]
  exact ⟨transfer up down (le_max_left _ _) (min_le_right _ _) h.down_nonneg,
    transfer down up (le_max_right _ _) (min_le_left _ _) h.up_nonneg⟩

private theorem polynomial_majorant (p : Polynomial ℝ) {d : ℕ} (hdegree : p.natDegree ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → p.eval x ≤ C * x ^ d := by
  let C := ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|
  refine ⟨C, Finset.sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  intro x hx
  rw [Polynomial.eval_eq_sum_range, show C = ∑ i ∈ Finset.range (p.natDegree + 1),
    |p.coeff i| from rfl, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hid : i ≤ d := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hdegree
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hid) (abs_nonneg _))

/-- The family has unbounded lengths. For every real polynomial of at most
the chosen degree, all sufficiently long members violate its bound. -/
theorem stable_family_above_degree {α : Type*} {length : α → ℕ} {up down mixed : α → ℝ}
    (data : HalfGraphPadding length up down mixed) (d : ℕ) :
    ∃ family : Set α, PStable length down family ∧
      (∀ cutoff : ℕ, ∃ D ∈ family, cutoff ≤ length D) ∧
      ∀ p : Polynomial ℝ, p.natDegree ≤ d →
        ∃ cutoff : ℕ, ∀ D ∈ family, cutoff ≤ length D → p.eval (length D : ℝ) < down D := by
  let k := d + 7
  let n := fun m => paddedLength k (data.sourceRatio m)
  obtain ⟨threshold, hthreshold⟩ := eventually_atTop.mp (eventually_power_le_halfGraph k)
  let M := max threshold 2
  let member := fun m => data.pad m (n m - 2 * m)
  have bounds (m : ℕ) (hm : M ≤ m) :
      2 * m ≤ length (member m) ∧
        down (member m) ≤ 3 * (length (member m) : ℝ) ^ (k + 6) ∧
        (length (member m) : ℝ) ^ (d + 1) ≤ (2 : ℝ) ^ k * (2 * down (member m) + 1) := by
    have hm2 : 2 ≤ m := (le_max_right threshold 2).trans hm
    obtain ⟨hsize, hrUpper, hrLower⟩ := paddedLength_bounds (k := k) (by dsimp [k]; omega) hm2
      ((hthreshold m ((le_max_left threshold 2).trans hm)).trans (data.halfGraph_lower m hm2))
    change 2 * m ≤ n m at hsize
    have hlen : length (member m) = n m := by
      dsimp [member]
      rw [data.length_pad m hm2, Nat.add_sub_of_le hsize]
    have hup : up (member m) = data.sourceRatio m := data.up_pad m hm2 _
    have hx : (1 : ℝ) ≤ (length (member m) : ℝ) := by
      exact_mod_cast (show 1 ≤ length (member m) by rw [hlen]; omega)
    have hx0 : (0 : ℝ) ≤ (length (member m) : ℝ) := zero_le_one.trans hx
    let x := (length (member m) : ℝ)
    obtain ⟨upTransfer, downTransfer⟩ :=
      appendix_transfer hx (data.appendix m hm2 (n m - 2 * m))
    change up (member m) ≤ x ^ 6 * (2 * down (member m) + 1) at upTransfer
    change down (member m) ≤ x ^ 6 * (2 * up (member m) + 1) at downTransfer
    have upUpper : up (member m) ≤ x ^ k := by simpa only [hup, x, hlen] using hrUpper
    have upLower : x ^ k ≤ (2 : ℝ) ^ k * up (member m) := by
      simpa only [hup, x, hlen] using hrLower
    refine ⟨hlen ▸ hsize, ?_, ?_⟩
    · calc
        down (member m) ≤ x ^ 6 * (2 * up (member m) + 1) := downTransfer
        _ ≤ x ^ 6 * (3 * x ^ k) := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hx0 _)
          linarith only [upUpper, one_le_pow₀ hx (n := k)]
        _ = 3 * x ^ (k + 6) := by rw [pow_add]; ring
    · have hk : k = 6 + (d + 1) := by dsimp [k]; omega
      apply le_of_mul_le_mul_left _ (pow_pos (zero_lt_one.trans_le hx) 6)
      calc
        x ^ 6 * x ^ (d + 1) = x ^ k := by rw [← pow_add, ← hk]
        _ ≤ (2 : ℝ) ^ k * up (member m) := upLower
        _ ≤ (2 : ℝ) ^ k * (x ^ 6 * (2 * down (member m) + 1)) :=
          mul_le_mul_of_nonneg_left upTransfer (by positivity)
        _ = x ^ 6 * ((2 : ℝ) ^ k * (2 * down (member m) + 1)) := by ring
  let family : Set α := {D | ∃ m, M ≤ m ∧ member m = D}
  refine ⟨family, ?_, ?_, ?_⟩
  · refine ⟨Polynomial.C 3 * Polynomial.X ^ (k + 6), ?_⟩
    rintro D ⟨m, hm, rfl⟩
    simpa using (bounds m hm).2.1
  · intro cutoff
    let m := max M cutoff
    have hm : M ≤ m := le_max_left _ _
    have hsize := (bounds m hm).1
    refine ⟨member m, ⟨m, hm, rfl⟩, (le_max_right M cutoff).trans ?_⟩
    change m ≤ length (member m)
    omega
  · intro p hp
    obtain ⟨C, _, hp_bound⟩ := polynomial_majorant p hp
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 : ℝ) ^ k * (2 * C + 1))
    refine ⟨N, ?_⟩
    rintro D ⟨m, hm, rfl⟩ hN_len
    obtain ⟨hsize, _, lower⟩ := bounds m hm
    let x := (length (member m) : ℝ)
    have hx : 1 ≤ x := by
      dsimp [x]
      exact_mod_cast (show 1 ≤ length (member m) by omega)
    have hxLarge : (2 : ℝ) ^ k * (2 * C + 1) < x :=
      hN.trans_le (by dsimp [x]; exact_mod_cast hN_len)
    apply (hp_bound x hx).trans_lt
    by_contra! hdown
    have hpow : (1 : ℝ) ≤ x ^ d := one_le_pow₀ hx
    have hmul : ((2 : ℝ) ^ k * (2 * C + 1)) * x ^ d < x ^ (d + 1) := by
      rw [pow_succ x d, mul_comm (x ^ d) x]
      exact mul_lt_mul_of_pos_right hxLarge (zero_lt_one.trans_le hpow)
    have hupper : (2 : ℝ) ^ k * (2 * down (member m) + 1) ≤
        ((2 : ℝ) ^ k * (2 * C + 1)) * x ^ d := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [hdown, hpow]
    exact (hmul.not_ge (lower.trans hupper))

/-- The original unrestricted existential over all real polynomials fails even
when each family is allowed its own finite set of exceptions. -/
theorem no_universal_polynomial {α : Type*} {length : α → ℕ} {up down mixed : α → ℝ}
    (data : HalfGraphPadding length up down mixed) : ¬ UniversalBound length down := by
  rintro ⟨p, universal⟩
  obtain ⟨family, stable, unbounded, violations⟩ := stable_family_above_degree data p.natDegree
  obtain ⟨B, hB⟩ := ((universal family stable).image length).bddAbove
  obtain ⟨cutoff, hcutoff⟩ := violations p le_rfl
  obtain ⟨D, hD, hlen⟩ := unbounded (max cutoff (B + 1))
  have hbad := hcutoff D hD ((le_max_left _ _).trans hlen)
  have hle : length D ≤ B := hB ⟨D, ⟨hD, hbad⟩, rfl⟩
  have hgt : B + 1 ≤ length D := (le_max_right _ _).trans hlen
  omega

end PStablePaddingScale
