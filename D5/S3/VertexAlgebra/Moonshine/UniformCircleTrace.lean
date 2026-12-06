/- GID: D5/S3/VertexAlgebra/Moonshine/UniformCircleTrace
   generality: G
   mirror-B: D5/B/S3/VertexAlgebra/Moonshine/UniformCircleTrace
   mirror-E: none(waiver:registration-audit-pending)
   anchors: [mathlib/module/Mathlib.Algebra.Order.BigOperators.Ring.Finset]
   utility: none
   digest: Uniform chord recovery from row and column products of unit phases. -/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.CastCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Omega original.

Pure fusion normalizations give row and column products equal to one.
For an arbitrary finite rectangular array of unit complex phases, these
constraints control every squared chord by the total squared chord defect.
The phases may depend on both labels; no translation equivariance is assumed.

This is the scalar estimate for the uniform marked circle trace. Constructing
the circle carrier and identifying its observable with a geometric collar
coefficient are separate inputs. The source-bound escape audit is unfinished.
-/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.VertexAlgebra.Moonshine.UniformCircleTrace

private theorem norm_prod_sub_one_le {ι : Type*} (s : Finset ι) (u : ι → ℂ)
    (hu : ∀ k ∈ s, ‖u k‖ = 1) :
    ‖(∏ k ∈ s, u k) - 1‖ ≤ ∑ k ∈ s, ‖u k - 1‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    rw [Finset.prod_insert hks, Finset.sum_insert hks]
    calc
      ‖u k * (∏ l ∈ s, u l) - 1‖ =
          ‖u k * ((∏ l ∈ s, u l) - 1) + (u k - 1)‖ := by congr 1; ring
      _ ≤ ‖u k * ((∏ l ∈ s, u l) - 1)‖ + ‖u k - 1‖ := norm_add_le _ _
      _ = ‖(∏ l ∈ s, u l) - 1‖ + ‖u k - 1‖ := by
        rw [norm_mul, hu k (Finset.mem_insert_self k s), one_mul]
      _ ≤ ‖u k - 1‖ + ∑ l ∈ s, ‖u l - 1‖ := by
        have h := ih (fun l hl => hu l (Finset.mem_insert_of_mem hl))
        linarith

private theorem sq_norm_prod_sub_one_le {ι : Type*} (s : Finset ι) (u : ι → ℂ)
    (hu : ∀ k ∈ s, ‖u k‖ = 1) :
    ‖(∏ k ∈ s, u k) - 1‖ ^ 2 ≤ (s.card : ℝ) * ∑ k ∈ s, ‖u k - 1‖ ^ 2 := by
  have h := norm_prod_sub_one_le s u hu
  have hsq := pow_le_pow_left₀ (norm_nonneg ((∏ k ∈ s, u k) - 1)) h 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun k => ‖u k - 1‖) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  exact hsq.trans (by simpa only [mul_comm] using hcs)

private theorem norm_sub_one_of_mul_eq_one (u v : ℂ) (hv : ‖v‖ = 1)
    (h : u * v = 1) : ‖u - 1‖ = ‖v - 1‖ := by
  calc
    ‖u - 1‖ = ‖(u - 1) * v‖ := by rw [norm_mul, hv, mul_one]
    _ = ‖1 - v‖ := by rw [sub_mul, one_mul, h]
    _ = ‖v - 1‖ := norm_sub_rev _ _

/-- Row and column pure fusion normalizations force uniform quantitative recovery
of every phase. This holds on every finite rectangle of side lengths at least two,
without any equivariance or constancy assumption on the array. -/
theorem rectangle_chord_recovery {α β : Type*} [Fintype α] [Fintype β]
    (z : α → β → ℂ) (hunit : ∀ a b, ‖z a b‖ = 1)
    (hrow : ∀ a, ∏ b, z a b = 1) (hcol : ∀ b, ∏ a, z a b = 1)
    (hm : 2 ≤ Fintype.card α) (hn : 2 ≤ Fintype.card β) (i : α) (j : β) :
    ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) * ‖z i j - 1‖ ^ 2 ≤
      ((Fintype.card α : ℝ) - 1) * ((Fintype.card β : ℝ) - 1) *
        ∑ a, ∑ b, ‖z a b - 1‖ ^ 2 := by
  classical
  let s : Finset α := Finset.univ.erase i
  let t : Finset β := Finset.univ.erase j
  have hrow_mul (a : α) : (∏ b ∈ t, z a b) * z a j = 1 := by
    rw [Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    exact hrow a
  have hcol_mul : (∏ a ∈ s, z a j) * z i j = 1 := by
    rw [Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    exact hcol j
  have hrectangle_mul : (∏ a ∈ s, z a j) * (∏ a ∈ s, ∏ b ∈ t, z a b) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun a _ => by rw [mul_comm]; exact hrow_mul a)
  have hcol_ne : (∏ a ∈ s, z a j) ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at hcol_mul
    exact zero_ne_one hcol_mul
  have hrectangle : (∏ a ∈ s, ∏ b ∈ t, z a b) = z i j := by
    apply mul_left_cancel₀ hcol_ne
    exact hrectangle_mul.trans hcol_mul.symm
  have hR := sq_norm_prod_sub_one_le t (z i) (fun b _ => hunit i b)
  rw [norm_sub_one_of_mul_eq_one _ _ (hunit i j) (hrow_mul i)] at hR
  have hC := sq_norm_prod_sub_one_le s (fun a => z a j) (fun a _ => hunit a j)
  rw [norm_sub_one_of_mul_eq_one _ _ (hunit i j) hcol_mul] at hC
  have hQ := sq_norm_prod_sub_one_le (s ×ˢ t) (fun p => z p.1 p.2)
    (fun p _ => hunit p.1 p.2)
  rw [Finset.prod_product, hrectangle, Finset.card_product, Nat.cast_mul,
    Finset.sum_product] at hQ
  have hs : (s.card : ℝ) = (Fintype.card α : ℝ) - 1 := by
    exact Finset.cast_card_erase_of_mem (Finset.mem_univ i)
  have ht : (t.card : ℝ) = (Fintype.card β : ℝ) - 1 := by
    exact Finset.cast_card_erase_of_mem (Finset.mem_univ j)
  have hsplit : (∑ a, ∑ b, ‖z a b - 1‖ ^ 2) =
      ‖z i j - 1‖ ^ 2 + (∑ b ∈ t, ‖z i b - 1‖ ^ 2) +
        (∑ a ∈ s, ‖z a j - 1‖ ^ 2) + ∑ a ∈ s, ∑ b ∈ t, ‖z a b - 1‖ ^ 2 := by
    have hinner (a : α) := Finset.add_sum_erase Finset.univ
      (fun b => ‖z a b - 1‖ ^ 2) (Finset.mem_univ j)
    rw [← Finset.add_sum_erase Finset.univ (fun a => ∑ b, ‖z a b - 1‖ ^ 2)
      (Finset.mem_univ i), ← hinner i]
    simp_rw [← hinner]
    rw [Finset.sum_add_distrib]
    ring
  rw [hs] at hC
  rw [ht] at hR
  rw [hs, ht] at hQ
  have ha : 0 ≤ (Fintype.card α : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hm
    linarith
  have hb : 0 ≤ (Fintype.card β : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card β := by exact_mod_cast hn
    linarith
  have hRw := mul_le_mul_of_nonneg_left hR ha
  have hCw := mul_le_mul_of_nonneg_left hC hb
  rw [hsplit]
  nlinarith [hRw, hCw, hQ]

end D5.S3.VertexAlgebra.Moonshine.UniformCircleTrace
