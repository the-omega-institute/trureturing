/- GID: D5/S3/Weil/ZeroData/SquaredMultiplicityTail
   generality: I
   mirror-B: D5/B/S3/Weil/ZeroData/SquaredMultiplicityTail
   mirror-E: none(waiver:positive-zero-tail)
   anchors: []
   utility: none
   digest: An explicit unconditional tail bound for squared analytic zero multiplicities. -/

import D5.S3.Weil.ZeroData.ExplicitLargeHeightZeroCount
import D5.S3.Weil.ZetaBridge.ZeroDataNonemptyIffInfinite
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import OmegaBuild.Commands

/-!
# Squared analytic multiplicities

Distinct nontrivial zeta zeros carry their exact analytic multiplicities.
Half-window counting and the two zero symmetries give an explicit summable
majorant for the squared-multiplicity reciprocal-norm mass. Neither RH nor
simplicity is a premise. The logarithmic tail is bounded by a discrete
potential, without an improper integral.

The input count is the explicit Jensen estimate in
`ExplicitLargeHeightZeroCount`; the elementary window-square and discrete
potential argument is supplied here. No optimality or literature priority
is claimed for the resulting constant.
-/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace D5.S3.Weil.ZeroData.SquaredMultiplicityTail

open scoped BigOperators ComplexConjugate ENNReal
open D5.S3.Weil.ZeroSum
open D5.S3.Weil.ZetaBridge.ZeroDataNonemptyIffInfinite
open D5.S3.Weil.ZeroData.ExplicitLargeHeightZeroCount
open Zeta23 Zeta23.RvM

/-- Reciprocal norm-square weighted by squared analytic multiplicity. -/
def squareTerm (Z : ZeroData) (k : ℕ) : ℝ :=
  (Z.multiplicity k : ℝ)^2 / Complex.normSq (Z.zero k)

/-- The positive extended tail, with its boundary excluded. -/
def squareTail (Z : ZeroData) (K : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (if K < |(Z.zero k).im| then squareTerm Z k else 0)

/-- The explicit logarithmic upper bound for the tail. -/
def tailBound (K : ℝ) : ℝ :=
  16384 * ((Real.log (K+3))^2/K^2 +
    ((Real.log (K+3))^2 + 2*Real.log (K+3) + 2)/K)

private def kernel (x : ℝ) : ℝ := (Real.log (x+3))^2 / x^2
private def potential (x : ℝ) : ℝ :=
  ((Real.log (x+3))^2 + 2*Real.log (x+3) + 2) / x

private theorem potential_step (x : ℝ) (hx : 0 < x) :
    kernel (x+1) + potential (x+1) ≤ potential x := by
  let L := Real.log (x+3)
  let M := L + 1/(x+3)
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hlog : Real.log (x+4) ≤ M := by
    have h := Real.log_le_sub_one_of_pos
      (div_pos (by linarith : 0 < x+4) (by linarith : 0 < x+3))
    rw [Real.log_div (by linarith) (by linarith)] at h
    dsimp [M, L]
    have he : (x+4)/(x+3)-1 = 1/(x+3) := by
      field_simp [ne_of_gt (show 0 < x+3 by linarith)]
      <;> ring
    rw [he] at h
    linarith
  have hn : 0 ≤ Real.log (x+4) := Real.log_nonneg (by linarith)
  have hs : (Real.log (x+4))^2 ≤ M^2 := (sq_le_sq₀ hn hM).mpr hlog
  have hp : (Real.log (x+4))^2 + 2*Real.log (x+4) + 2 ≤ M^2+2*M+2 := by
    linarith
  have hpoly : 0 ≤ (x+3)^2*L^2 + 2*(2*x+3)*(x+3)*L + 5*x^2+22*x+18 := by
    positivity
  have heq : (L^2+2*L+2)/x - (M^2+2*M+2)/(x+1) - M^2/(x+1)^2 =
      ((x+3)^2*L^2 + 2*(2*x+3)*(x+3)*L + 5*x^2+22*x+18) /
        (x*(x+1)^2*(x+3)^2) := by
    dsimp [M]
    field_simp [ne_of_gt hx, ne_of_gt (show 0 < x+1 by linarith),
      ne_of_gt (show 0 < x+3 by linarith)]
    <;> ring
  have hres : 0 ≤ (L^2+2*L+2)/x - (M^2+2*M+2)/(x+1) - M^2/(x+1)^2 := by
    rw [heq]
    exact div_nonneg hpoly (by positivity)
  have h1 := div_le_div_of_nonneg_right hs (sq_nonneg (x+1))
  have h2 := div_le_div_of_nonneg_right hp (by linarith : 0 ≤ x+1)
  unfold kernel potential
  rw [show x+1+3 = x+4 by ring]
  change _ ≤ (L^2+2*L+2)/x
  linarith

private theorem kernel_sum_bound (K : ℝ) (hK : 0 < K) (N : ℕ) :
    ∑ j ∈ Finset.range N, kernel (K+j) ≤ kernel K + potential K := by
  have hlogK : 0 ≤ Real.log (K+3) := Real.log_nonneg (by linarith)
  have ht (n : ℕ) :
      (∑ j ∈ Finset.range n, kernel (K+(j:ℝ)+1)) + potential (K+n) ≤ potential K := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      simp only [Nat.cast_add, Nat.cast_one, ← add_assoc]
      have hs := potential_step (K+n) (by positivity)
      linarith
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact add_nonneg (by unfold kernel; positivity) (by unfold potential; positivity)
  | succ n =>
    rw [Finset.sum_range_succ']
    have hs := ht n
    have hlog : 0 ≤ Real.log (K+n+3) :=
      Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
    have hp : 0 ≤ potential (K+n) := by unfold potential; positivity
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc]
    linarith

private theorem right_half_mass (Z : ZeroData) (s : Finset ℕ) (u : ℝ)
    (hu : 4 ≤ u)
    (hs : ∀ k ∈ s, u < (Z.zero k).im ∧ (Z.zero k).im ≤ u + 1 ∧
      1 / 2 ≤ (Z.zero k).re) :
    ∑ k ∈ s, (Z.multiplicity k : ℝ) ≤ 64*Real.log (u+3) := by
  classical
  let W := zetaZeroConfig.window u (u+1) ∩ {ρ : ℂ | 1/2 ≤ ρ.re}
  have hW : W.Finite := (zetaZeroConfig.window_finite u (u+1)).subset Set.inter_subset_left
  have hsub : s.image Z.zero ⊆ hW.toFinset := by
    intro ρ hρ
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hρ
    have hz : Zeta23.IsNontrivialZero (Z.zero k) := by
      simpa [D5.S3.Weil.ZeroSum.IsNontrivialZero,
        D5.S3.Weil.Convention.classicalZeta, Zeta23.IsNontrivialZero] using
        Z.zero_isNontrivial k
    exact hW.mem_toFinset.mpr ⟨⟨hz, (hs k hk).1, (hs k hk).2.1⟩, (hs k hk).2.2⟩
  calc
    (∑ k ∈ s, (Z.multiplicity k : ℝ)) =
        ∑ ρ ∈ s.image Z.zero, (zeroMult ρ : ℝ) := by
      rw [Finset.sum_image (fun a _ b _ h => Z.zero_injective h)]
      apply Finset.sum_congr rfl
      intro k _
      have ho := (hasZetaZeroMultiplicity_iff_analyticOrderAt_eq
        (Z.zero_isNontrivial k)).mp (Z.multiplicity_spec k)
      simp [zeroMult, ho]
    _ ≤ ∑ ρ ∈ hW.toFinset, (zeroMult ρ : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = NhalfR u := by
      unfold NhalfR
      exact (finsum_mem_eq_finite_toFinset_sum _ hW).symm
    _ ≤ 64*Real.log (u+3) := by
      simpa only [abs_of_nonneg (by linarith : 0 ≤ u)] using
        half_count_large_explicit u (by rwa [abs_of_nonneg (by linarith : 0 ≤ u)])

private theorem right_half_square (Z : ZeroData) (s : Finset ℕ) (u : ℝ)
    (hu : 4 ≤ u)
    (hs : ∀ k ∈ s, u < (Z.zero k).im ∧ (Z.zero k).im ≤ u + 1 ∧
      1 / 2 ≤ (Z.zero k).re) :
    ∑ k ∈ s, (Z.multiplicity k : ℝ)^2 ≤ (64*Real.log (u+3))^2 := by
  have h := right_half_mass Z s u hu hs
  exact (Finset.sum_sq_le_sq_sum_of_nonneg (fun k _ => Nat.cast_nonneg _)).trans
    ((sq_le_sq₀ (Finset.sum_nonneg (fun k _ => Nat.cast_nonneg _))
      (by apply mul_nonneg (by norm_num); apply Real.log_nonneg; linarith)).mpr h)

private theorem positive_cell_square (Z : ZeroData) (s : Finset ℕ) (u : ℝ)
    (hu : 4 ≤ u) (hs : ∀ k ∈ s, u < (Z.zero k).im ∧ (Z.zero k).im ≤ u + 1) :
    ∑ k ∈ s, (Z.multiplicity k : ℝ)^2 ≤ 2*(64*Real.log (u+3))^2 := by
  classical
  let A := s.filter (fun k => 1/2 ≤ (Z.zero k).re)
  let B := s.filter (fun k => ¬ 1/2 ≤ (Z.zero k).re)
  have ha := right_half_square Z A u hu (by
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    exact ⟨(hs k hk'.1).1, (hs k hk'.1).2, hk'.2⟩)
  have hb := right_half_square Z (B.image (Z.reflection.trans Z.conjugation)) u hu (by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    have hj' := Finset.mem_filter.mp hj
    simp only [Equiv.trans_apply]
    rw [Z.zero_conjugation, Z.zero_reflection]
    simp only [Complex.conj_re, Complex.sub_re, Complex.one_re,
      Complex.conj_im, Complex.sub_im, Complex.one_im, zero_sub, neg_neg]
    exact ⟨(hs j hj'.1).1, (hs j hj'.1).2, by linarith [hj'.2]⟩)
  rw [Finset.sum_image (fun a _ b _ h => (Z.reflection.trans Z.conjugation).injective h)] at hb
  simp only [Equiv.trans_apply, Z.multiplicity_conjugation,
    Z.multiplicity_reflection] at hb
  have he := Finset.sum_filter_add_sum_filter_not s
    (fun k => 1/2 ≤ (Z.zero k).re) (fun k => (Z.multiplicity k : ℝ)^2)
  change (∑ k ∈ A, _) + (∑ k ∈ B, _) = _ at he
  linarith

private theorem absolute_cell_square (Z : ZeroData) (s : Finset ℕ) (u : ℝ)
    (hu : 4 ≤ u) (hs : ∀ k ∈ s, u < |(Z.zero k).im| ∧ |(Z.zero k).im| ≤ u + 1) :
    ∑ k ∈ s, (Z.multiplicity k : ℝ)^2 ≤ 4*(64*Real.log (u+3))^2 := by
  classical
  let A := s.filter (fun k => 0 ≤ (Z.zero k).im)
  let B := s.filter (fun k => ¬ 0 ≤ (Z.zero k).im)
  have ha := positive_cell_square Z A u hu (by
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    simpa only [abs_of_nonneg hk'.2] using hs k hk'.1)
  have hb := positive_cell_square Z (B.image Z.conjugation) u hu (by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    have hj' := Finset.mem_filter.mp hj
    rw [Z.zero_conjugation, Complex.conj_im]
    simpa only [abs_of_neg (lt_of_not_ge hj'.2)] using hs j hj'.1)
  rw [Finset.sum_image (fun a _ b _ h => Z.conjugation.injective h)] at hb
  simp only [Z.multiplicity_conjugation] at hb
  have he := Finset.sum_filter_add_sum_filter_not s
    (fun k => 0 ≤ (Z.zero k).im) (fun k => (Z.multiplicity k : ℝ)^2)
  change (∑ k ∈ A, _) + (∑ k ∈ B, _) = _ at he
  linarith

private theorem absolute_cell_bound (Z : ZeroData) (s : Finset ℕ) (u : ℝ)
    (hu : 4 ≤ u) (hs : ∀ k ∈ s, u < |(Z.zero k).im| ∧ |(Z.zero k).im| ≤ u + 1) :
    ∑ k ∈ s, squareTerm Z k ≤ 16384*kernel u := by
  have hu0 : 0 < u := by linarith
  have hd (k : ℕ) (hk : k ∈ s) : u^2 ≤ Complex.normSq (Z.zero k) := by
    have hi := (hs k hk).1
    have hi2 : u^2 ≤ |(Z.zero k).im|^2 :=
      pow_le_pow_left₀ hu0.le hi.le 2
    rw [Complex.normSq_apply]
    nlinarith [sq_abs (Z.zero k).im, sq_nonneg (Z.zero k).re]
  have hc := absolute_cell_square Z s u hu hs
  calc
    (∑ k ∈ s, squareTerm Z k) ≤ ∑ k ∈ s, (Z.multiplicity k : ℝ)^2/u^2 := by
      apply Finset.sum_le_sum
      intro k hk
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (hd k hk)
    _ = (∑ k ∈ s, (Z.multiplicity k : ℝ)^2)/u^2 := by rw [Finset.sum_div]
    _ ≤ (4*(64*Real.log (u+3))^2)/u^2 :=
      div_le_div_of_nonneg_right hc (sq_nonneg _)
    _ = 16384*kernel u := by unfold kernel; ring

private theorem bounded_tail_sum (Z : ZeroData) (K : ℝ) (hK : 4 ≤ K) (N : ℕ)
    (s : Finset ℕ) (hs : ∀ k ∈ s, K < |(Z.zero k).im| ∧ |(Z.zero k).im| ≤ K+N) :
    ∑ k ∈ s, squareTerm Z k ≤ 16384*∑ j ∈ Finset.range N, kernel (K+j) := by
  classical
  induction N generalizing s with
  | zero =>
    have he : s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      have h := hs k hk
      simp only [Nat.cast_zero, add_zero] at h
      exact (not_lt_of_ge h.2) h.1
    simp [he]
  | succ n ih =>
    let A := s.filter (fun k => |(Z.zero k).im| ≤ K+n)
    let B := s.filter (fun k => ¬ |(Z.zero k).im| ≤ K+n)
    have ha := ih A (by
      intro k hk
      have hk' := Finset.mem_filter.mp hk
      exact ⟨(hs k hk'.1).1, hk'.2⟩)
    have hb := absolute_cell_bound Z B (K+n) (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (by
      intro k hk
      have hk' := Finset.mem_filter.mp hk
      refine ⟨lt_of_not_ge hk'.2, ?_⟩
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using (hs k hk'.1).2)
    have he := Finset.sum_filter_add_sum_filter_not s
      (fun k => |(Z.zero k).im| ≤ K+n) (squareTerm Z)
    change (∑ k ∈ A, _) + (∑ k ∈ B, _) = _ at he
    rw [Finset.sum_range_succ]
    nlinarith

private theorem finite_tail_bound (Z : ZeroData) (K : ℝ) (hK : 4 ≤ K)
    (s : Finset ℕ) (hs : ∀ k ∈ s, K < |(Z.zero k).im|) :
    ∑ k ∈ s, squareTerm Z k ≤ tailBound K := by
  obtain ⟨N, hN⟩ := exists_nat_gt (∑ k ∈ s, |(Z.zero k).im|)
  have hupper (k : ℕ) (hk : k ∈ s) : |(Z.zero k).im| ≤ K+N := by
    have h := Finset.single_le_sum (fun j _ => abs_nonneg (Z.zero j).im) hk
    linarith
  have hb := bounded_tail_sum Z K hK N s (fun k hk => ⟨hs k hk, hupper k hk⟩)
  have ht := kernel_sum_bound K (by linarith) N
  unfold tailBound
  change _ ≤ 16384*(kernel K + potential K)
  linarith

/-- Uniform explicit squared-multiplicity tail for actual zeta zeros.
The sum is over distinct zeros, and its ordinate boundary is strict. -/
theorem actual_squared_multiplicity_tail (Z : ZeroData) (K : ℝ) (hK : 4 ≤ K) :
    squareTail Z K ≤ ENNReal.ofReal (tailBound K) := by
  classical
  let f : ℕ → ℝ := fun k => if K < |(Z.zero k).im| then squareTerm Z k else 0
  have hn : 0 ≤ f := by
    intro k
    dsimp [f]
    split_ifs
    · exact div_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)
    · exact le_rfl
  have hb (s : Finset ℕ) : ∑ k ∈ s, f k ≤ tailBound K := by
    rw [show (∑ k ∈ s, f k) =
      ∑ k ∈ s.filter (fun k => K < |(Z.zero k).im|), squareTerm Z k by
        simp [f, Finset.sum_filter]]
    exact finite_tail_bound Z K hK _ (fun k hk => (Finset.mem_filter.mp hk).2)
  have hsum : Summable f := summable_of_sum_le hn hb
  rw [squareTail, ← ENNReal.ofReal_tsum_of_nonneg hn hsum]
  exact ENNReal.ofReal_le_ofReal (Real.tsum_le_of_sum_le hn hb)

#print axioms actual_squared_multiplicity_tail

end D5.S3.Weil.ZeroData.SquaredMultiplicityTail
