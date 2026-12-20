/- GID: D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Fundamental
   generality: G
   mirror-B: D5/B/S3/Combinatorics/NonBacktracking/ExpandedChain/Fundamental
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fundamental matrix and Poisson equation for finite doubly stochastic chains. -/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The finite doubly stochastic Poisson equation -/

@[expose] public section

open Matrix Relation

namespace D5.S3.Combinatorics.NonBacktracking.ExpandedChain

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every state can reach every other by positive transitions. -/
def Irreducible (Q : Matrix ι ι ℝ) : Prop :=
  ∀ i j, ReflTransGen (fun a b => 0 < Q a b) i j

/-- Uniform stationary projection on the state space of the core chain. -/
noncomputable def uniform : Matrix ι ι ℝ := fun _ _ => 1 / (Fintype.card ι : ℝ)

/-- Fundamental matrix of the core chain. -/
noncomputable def fundamental (Q : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 - Q + uniform)⁻¹

/-- A state attaining a global maximum propagates its value along each positive
transition if its value is a stochastic average of its successors. -/
theorem eq_of_positive_of_maximum {Q : Matrix ι ι ℝ} (hQ : Q ∈ rowStochastic ℝ ι)
    {f : ι → ℝ} {a b : ι} (hmax : ∀ c, f c ≤ f a)
    (havg : (Q *ᵥ f) a = f a) (hab : 0 < Q a b) :
    f b = f a := by
  have hz : (∑ c, Q a c * (f a - f c)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_row_of_mem_rowStochastic hQ, one_mul]
    change f a - (Q *ᵥ f) a = 0
    rw [havg, sub_self]
  have hb := (Finset.sum_eq_zero_iff_of_nonneg
    (fun c (_ : c ∈ Finset.univ) => mul_nonneg (hQ.1 a c) (sub_nonneg.mpr (hmax c)))).mp
    hz b (Finset.mem_univ b)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left hab.ne')).symm

private theorem sum_mulVec {Q : Matrix ι ι ℝ} (hQ : Q ∈ colStochastic ℝ ι) (f : ι → ℝ) :
    (∑ i, (Q *ᵥ f) i) = ∑ i, f i := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_col_of_mem_colStochastic hQ, one_mul]

private theorem isUnit_system [Nonempty ι] {Q : Matrix ι ι ℝ}
    (hrow : Q ∈ rowStochastic ℝ ι) (hcol : Q ∈ colStochastic ℝ ι)
    (hirr : Irreducible Q) :
    IsUnit (1 - Q + uniform).det := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y hxy
  apply sub_eq_zero.mp
  let f := x - y
  have hf : (1 - Q + uniform) *ᵥ f = 0 := by
    change (1 - Q + uniform) *ᵥ (x - y) = 0
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hpoint (i : ι) :
      f i - (Q *ᵥ f) i + (1 / (Fintype.card ι : ℝ)) * ∑ j, f j = 0 := by
    have hi := congrFun hf i
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, one_mulVec, Pi.add_apply, Pi.sub_apply] at hi
    simpa [uniform, Matrix.mulVec, dotProduct, Finset.mul_sum] using hi
  have hsum : (∑ i, f i) = 0 := by
    have hs := Finset.sum_eq_zero (fun i (_ : i ∈ Finset.univ) => hpoint i)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_mulVec hcol, sub_self,
      zero_add, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hs
    rwa [← mul_assoc, mul_one_div_cancel hn, one_mul] at hs
  have havg (i : ι) : (Q *ᵥ f) i = f i := by
    have := hpoint i
    rw [hsum, mul_zero, add_zero] at this
    exact (sub_eq_zero.mp this).symm
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hc (b : ι) : f b = f a := by
    induction hirr a b with
    | refl => rfl
    | @tail b c _ hbc ih =>
      exact (eq_of_positive_of_maximum hrow
        (fun j => (ha j (Finset.mem_univ j)).trans_eq ih.symm) (havg b) hbc).trans ih
  simp_rw [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have ha0 : f a = 0 := (mul_eq_zero.mp hsum).resolve_left hn
  exact funext fun i => (hc i).trans ha0

/-- The fundamental matrix is a two-sided inverse and solves the Poisson equation on
the mean-zero subspace. Periodicity does not affect these identities. -/
theorem fundamental_spec [Nonempty ι] {Q : Matrix ι ι ℝ}
    (hrow : Q ∈ rowStochastic ℝ ι) (hcol : Q ∈ colStochastic ℝ ι)
    (hirr : Irreducible Q) :
    (1 - Q + uniform) * fundamental Q = 1 ∧
    fundamental Q * (1 - Q + uniform) = 1 ∧
    (1 - Q) * fundamental Q = 1 - uniform := by
  have hu := isUnit_system hrow hcol hirr
  have hleft : (1 - Q + uniform) * fundamental Q = 1 := Matrix.mul_nonsing_inv _ hu
  have hright : fundamental Q * (1 - Q + uniform) = 1 := Matrix.nonsing_inv_mul _ hu
  have hJQ : uniform * Q = uniform := by
    ext i j
    simp [Matrix.mul_apply, uniform, ← Finset.mul_sum, sum_col_of_mem_colStochastic hcol]
  have hJJ : (uniform : Matrix ι ι ℝ) * uniform = uniform := by
    have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    ext i j
    simp only [Matrix.mul_apply, uniform, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, mul_one_div_cancel hn, one_mul]
  have hJ : uniform * fundamental Q = uniform := by
    calc
      _ = (uniform * (1 - Q + uniform)) * fundamental Q := by
        rw [mul_add, mul_sub, mul_one, hJQ, sub_self, zero_add, hJJ]
      _ = _ := by rw [mul_assoc, hleft, mul_one]
  refine ⟨hleft, hright, ?_⟩
  rw [add_mul, hJ] at hleft
  exact eq_sub_of_add_eq hleft

/-- The zero-at-target potential with traversal costs `length`. -/
noncomputable def corePotential (Q : Matrix ι ι ℝ) (length : ι → ℝ) (i j : ι) : ℝ :=
  let Z := fundamental Q
  (Z *ᵥ length) j - (Z *ᵥ length) i - (∑ b, length b) * (Z j i - Z i i)

/-- The potential's source is the traversal cost minus its total mass at the target. -/
theorem core_potential_spec [Nonempty ι] {Q : Matrix ι ι ℝ}
    (hrow : Q ∈ rowStochastic ℝ ι) (hcol : Q ∈ colStochastic ℝ ι)
    (hirr : Irreducible Q) (length : ι → ℝ) (i : ι) :
    corePotential Q length i i = 0 ∧
    ∀ j, corePotential Q length i j - (Q *ᵥ corePotential Q length i) j =
      length j - if j = i then ∑ b, length b else 0 := by
  refine ⟨by simp [corePotential], ?_⟩
  let d : ι → ℝ := length - (∑ b, length b) • Pi.single i 1
  have hd : (∑ b, d b) = 0 := by
    simp [d, Finset.sum_sub_distrib, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  let u := fundamental Q *ᵥ d
  have hu (b : ι) : corePotential Q length i b = u b - u i := by
    have hcol (j : ι) : (fundamental Q *ᵥ Pi.single i 1) j = fundamental Q j i := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    simp only [u, d, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hcol, corePotential]
    ring
  have hUd : (1 - Q) *ᵥ u = d := by
    rw [show u = fundamental Q *ᵥ d from rfl, mulVec_mulVec,
      (fundamental_spec hrow hcol hirr).2.2, sub_mulVec, one_mulVec]
    have hz : uniform *ᵥ d = 0 := by
      funext j
      simp [Matrix.mulVec, dotProduct, uniform, ← Finset.mul_sum, hd]
    rw [hz, sub_zero]
  intro j
  have hqu := congrFun hUd j
  rw [sub_mulVec, one_mulVec, Pi.sub_apply] at hqu
  have hshift : (Q *ᵥ corePotential Q length i) j = (Q *ᵥ u) j - u i := by
    simp only [Matrix.mulVec, dotProduct, hu, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, sum_row_of_mem_rowStochastic hrow, one_mul]
  rw [hu, hshift]
  rw [show u j - u i - ((Q *ᵥ u) j - u i) = u j - (Q *ᵥ u) j by ring, hqu]
  by_cases h : j = i <;> simp [d, h]

end D5.S3.Combinatorics.NonBacktracking.ExpandedChain
