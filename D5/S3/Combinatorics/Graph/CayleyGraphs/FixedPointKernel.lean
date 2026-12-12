/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/FixedPointKernel
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/FixedPointKernel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Unique fixed points in a doubly transitive action force a Cayley adjacency kernel. -/

/-
proof_shape: content
escape_witness: none
admission_basis: open-problem-resolution (#43332; Proved)
The theorem is the reusable fixed-point mechanism consumed by the Question 4.2 endpoint.
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-! The outgoing Cayley adjacency factors through a constant-entry permutation sum
on the pullbacks used in the kernel construction. -/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.FixedPointKernel

section Cayley

variable {G X : Type*} [Group G] [MulAction G X]

/-- Outgoing adjacency for the edge convention v * u⁻¹ ∈ C. -/
noncomputable def adjacency (C : Set (G × G)) [Finite C]
    (f : G × G → ℂ) (u : G × G) : ℂ :=
  letI := Fintype.ofFinite C
  ∑ c : C, f (c.val * u)

private noncomputable def tally (C : Set (G × G)) [Fintype C] [DecidableEq X]
    (x y : X) : ℂ :=
  ∑ c : C, if c.val.1 • x = y then 1 else 0

/-- A diagonally conjugation-invariant connection set whose first components fix
exactly one point induces a nonzero outgoing adjacency kernel. -/
theorem cayleyKernel_of_uniqueFixedPoint [Fintype X] [Nontrivial X]
    [MulAction.IsMultiplyPretransitive G X 2]
    (C : Set (G × G)) [Finite C]
    (stable : ∀ g : G, ∀ c : G × G, c ∈ C ↔ MulAut.conj (g, g) c ∈ C)
    (oneFixed : ∀ c : C, ∃! x : X, c.val.1 • x = x) :
    ∃ f : G × G → ℂ, f ≠ 0 ∧ ∀ u, adjacency C f u = 0 := by
  classical
  let := Fintype.ofFinite C
  let : MulAction.IsPretransitive G X := MulAction.isPretransitive_of_is_two_pretransitive
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  have equivariant (g : G) (x y : X) : tally C x y = tally C (g • x) (g • y) := by
    unfold tally
    let e : C ≃ C := Equiv.subtypeEquiv (MulAut.conj (g, g)).toEquiv (stable g)
    apply Fintype.sum_equiv e
    intro c
    have hc : (e c).val.1 = g * c.val.1 * g⁻¹ := rfl
    simp only [hc, mul_smul, inv_smul_smul, smul_left_cancel_iff]
  let d := tally C a a
  let e := tally C a b
  have diag (x : X) : tally C x x = d := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x a
    simpa only [hg] using equivariant g x x
  have off (x y : X) (hxy : x ≠ y) : tally C x y = e := by
    obtain ⟨g, hgx, hgy⟩ :=
      (MulAction.is_two_pretransitive_iff.mp inferInstance : ∀ {x y a b : X},
        x ≠ y → a ≠ b → ∃ g : G, g • x = a ∧ g • y = b) hxy hab
    simpa only [hgx, hgy] using equivariant g x y
  have hTrace : (∑ x : X, tally C x x) = (Fintype.card C : ℂ) := by
    unfold tally
    rw [Finset.sum_comm]
    calc
      _ = ∑ _c : C, (1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro c _
        obtain ⟨x, hx, hunique⟩ := oneFixed c
        have hiff (y : X) : c.val.1 • y = y ↔ y = x :=
          ⟨hunique y, fun he => he.symm ▸ hx⟩
        simp [hiff, Finset.sum_ite_eq']
      _ = _ := by simp
  have hRow : (∑ y : X, tally C a y) = (Fintype.card C : ℂ) := by
    unfold tally
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq]
  simp only [diag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hTrace
  have entries (y : X) : tally C a y = e + (if a = y then d - e else 0) := by
    by_cases hy : a = y
    · subst y
      simp [diag]
    · simp [hy, off a y hy]
  simp only [entries, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hRow
  have hn : (Fintype.card X : ℂ) - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (ne_of_gt (Fintype.one_lt_card (α := X)))
  have hde : d = e := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show ((Fintype.card X : ℂ) - 1) * (d - e) = 0 by
      linear_combination hTrace - hRow)).resolve_left hn
  have constant (x y : X) : tally C x y = d := by
    by_cases hxy : x = y
    · subst y
      exact diag x
    · rw [off x y hxy, hde]
  let f : G × G → ℂ := fun u =>
    (if u.1 • a = a then 1 else 0) - (if u.1 • a = b then 1 else 0)
  refine ⟨f, ?_, ?_⟩
  · intro hf
    have h := congrFun hf (1 : G × G)
    simp [f, hab] at h
  · intro u
    change (∑ c : C, f (c.val * u)) = 0
    simp only [f, Prod.fst_mul, mul_smul, Finset.sum_sub_distrib]
    change tally C (u.1 • a) a - tally C (u.1 • a) b = 0
    rw [constant, constant, sub_self]


end Cayley

end D5.S3.Combinatorics.Graph.CayleyGraphs.FixedPointKernel
