/- GID: D5/S3/Combinatorics/Permanental/SunTrigonometric/PermanentCycles
   generality: G
   mirror-B: none(waiver:covered-by-sun-trigonometric-permanents-blueprint)
   mirror-E: none(waiver:direct-lean-proof-component)
   anchors: []
   utility: none
   digest: Signed products of cycle sums expand the permanent, including singleton cycles. -/

module

public import OmegaBuild.Commands
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.SplitIfs

/-!
The permanent is an alternating sum of products of cycle sums. Singleton cycles
are included, so that the column fibres partition the entire index type.
-/

compile_only_with_mathlib

@[expose] public section

open Equiv Finset

namespace Omega.Permanent

/-- The cycles of a permutation, including its singleton cycles. -/
abbrev Cycles {ι : Type*} (σ : Equiv.Perm ι) := Quotient (Equiv.Perm.SameCycle.setoid σ)

/-- The cycle containing a column. -/
abbrev cycle {ι : Type*} (σ : Equiv.Perm ι) (j : ι) : Cycles σ := Quotient.mk _ j

noncomputable instance {ι : Type*} [Finite ι] (σ : Equiv.Perm ι) :
    Fintype (Cycles σ) :=
  Fintype.ofFinite _

private theorem preserve_cycles {ι β : Type*} [Finite ι] {σ : Equiv.Perm ι} {h : ι → β}
    (hh : ∀ j, h (σ j) = h j) {i j : ι} (hij : σ.SameCycle i j) : h i = h j := by
  obtain ⟨k, rfl⟩ := hij.exists_nat_pow_eq
  clear hij
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hh, ← ih]

private noncomputable def cycleAssignments {ι : Type*} [Finite ι] (σ : Equiv.Perm ι) :
    (Cycles σ → ι) ≃ {h : ι → ι // ∀ j, h (σ j) = h j} where
  toFun f := ⟨fun j => f (cycle σ j), fun j => congrArg f <| Quotient.sound <|
    (Equiv.Perm.SameCycle.rfl (f := σ) (x := j)).apply_left⟩
  invFun h := Quotient.lift h.1 (fun _ _ hij => preserve_cycles h.2 hij)
  left_inv f := by funext c; induction c using Quotient.ind; rfl
  right_inv h := by apply Subtype.ext; rfl

open Classical in
private theorem sum_sign_preserving {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ι → ι) :
    (∑ σ : Equiv.Perm ι, if ∀ j, h (σ j) = h j then (σ.sign : ℤ) else 0) =
      if Function.Injective h then 1 else 0 := by
  classical
  rw [← Finset.sum_filter]
  split_ifs with hi
  · rw [Finset.sum_eq_single 1]
    · simp
    · intro σ hσ hne
      exact (hne (Equiv.ext fun j => hi ((Finset.mem_filter.mp hσ).2 j))).elim
    · simp
  · obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hi
    let τ : Equiv.Perm ι := Equiv.swap a b
    have hf : ∀ j, h (τ j) = h j := by
      intro j
      by_cases ha : j = a
      · subst j
        simpa [τ] using hab.symm
      by_cases hb : j = b
      · subst j
        simpa [τ] using hab
      · simp [τ, Equiv.swap_apply_of_ne_of_ne ha hb]
    refine Finset.sum_involution (fun σ _ => τ * σ) ?_ ?_ ?_ ?_
    · intro σ _
      simp [τ, hne]
    · intro σ _ _ he
      have ht : τ = 1 := mul_right_cancel (b := σ) (by simpa using he)
      exact hne (by simpa [τ, eq_comm] using congrArg (fun π : Equiv.Perm ι => π a) ht)
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      simpa only [Equiv.Perm.mul_apply, hf] using hσ
    · intro σ _
      simp [τ, ← mul_assoc]

open Classical in
/-- A permanent is a signed sum over all permutations of the product of their
cycle sums. The cycle sum multiplies the entries of the columns of that cycle
in each row and sums the products over the rows. -/
theorem permanent_eq_sum_sign_cycles {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) :
    A.permanent = ∑ σ : Equiv.Perm ι, (((σ.sign : ℤˣ) : ℤ) : R) *
      ∏ c : Cycles σ, ∑ r : ι, ∏ j with cycle σ j = c, A r j := by
  classical
  symm
  calc
    _ = ∑ σ : Equiv.Perm ι, (↑↑σ.sign : R) *
        ∑ h : ι → ι, if ∀ j, h (σ j) = h j then ∏ j, A (h j) j else 0 := by
      apply Finset.sum_congr rfl
      intro σ _
      congr 1
      rw [Fintype.prod_sum, ← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
      apply Fintype.sum_equiv (cycleAssignments σ)
      intro f
      change _ = ∏ j, A (f (cycle σ j)) j
      rw [← Finset.prod_fiberwise Finset.univ (cycle σ) (fun j => A (f (cycle σ j)) j)]
      apply Finset.prod_congr rfl
      intro c _
      apply Finset.prod_congr rfl
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]
    _ = ∑ h : ι → ι, (if Function.Injective h then 1 else 0 : R) * ∏ j, A (h j) j := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _
      calc
        _ = ∑ σ : Perm ι, (if ∀ j, h (σ j) = h j then (↑↑σ.sign : R) else 0) *
            ∏ j, A (h j) j := by
          apply Finset.sum_congr rfl
          intro σ _
          split_ifs <;> simp
        _ = _ := ?_
      rw [← Finset.sum_mul]
      congr 1
      have hs := congrArg (Int.castRingHom R) (sum_sign_preserving h)
      simpa only [map_sum, apply_ite, map_one, map_zero, Int.coe_castRingHom] using hs
    _ = A.permanent := by
      rw [Matrix.permanent]
      let he : Equiv.Perm ι ≃ {h : ι → ι // Function.Injective h} :=
        { toFun := fun σ => ⟨σ, σ.injective⟩
          invFun := fun h => Equiv.ofBijective h.1 ⟨h.2, Finite.surjective_of_injective h.2⟩
          left_inv := fun _ => Equiv.ext fun _ => rfl
          right_inv := fun _ => Subtype.ext rfl }
      simp only [ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
      exact (Fintype.sum_equiv he (fun σ => ∏ i, A (σ i) i)
        (fun h => ∏ i, A (h.1 i) i) (fun σ => by
          change (∏ i, A (σ i) i) = ∏ i, A (σ i) i
          rfl)).symm

end Omega.Permanent
