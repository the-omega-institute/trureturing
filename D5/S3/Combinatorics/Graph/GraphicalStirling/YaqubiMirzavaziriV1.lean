/- GID: D5/S3/Combinatorics/Graph/GraphicalStirling/YaqubiMirzavaziriV1
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/GraphicalStirling/YaqubiMirzavaziriV1
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Basic, mathlib/module/Mathlib.GroupTheory.Perm.Cycle.Type]
   utility: none
   digest: Equality of graphical Stirling counts throughout the declared range is equivalent to excluding short supported cycles through two marks. -/

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Yaqubi and Mirzavaziri, arXiv:2602.02046v1, Definition 4.1 and Problem 6.4.

A supported permutation gives a partition into cyclically ordered blocks by taking its orbits
with their successors. Conversely, the chosen block successors define the permutation.
Every nonfixed vertex must be adjacent to its successor, including the closing edge of
each cycle. A singleton needs no edge. An adjacent pair has one cyclic order, and
reversing a supported order on three or more vertices gives a distinct cyclic order.
Each supported cyclic order contributes separately, with rotations representing the same order.

The first `r` labels in the paper correspond to the elements of `Fin n` with value less
than `r`. The theorem allows any marked set of cardinality `r` and asks for equality
throughout `1 <= r <= k <= n`.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.GraphicalStirling.YaqubiMirzavaziriV1

open Equiv (Perm)
open scoped Classical

/-- Each nonfixed vertex is adjacent to its successor in the permutation. -/
def Supported {n : ℕ} (G : SimpleGraph (Fin n)) (p : Perm (Fin n)) : Prop :=
  ∀ v, p v ≠ v → G.Adj v (p v)

private def cycleCount {n : ℕ} (p : Perm (Fin n)) : ℕ :=
  p.partition.parts.card

private noncomputable def supportedPermutations {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    Finset (Perm (Fin n)) :=
  Finset.univ.filter fun p => Supported G p ∧ cycleCount p = k

private def MarksSeparated {n : ℕ} (R : Finset (Fin n)) (p : Perm (Fin n)) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, p.SameCycle x y → x = y

/-- The number of supported oriented cycle partitions with exactly `k` blocks. -/
noncomputable def graphicalStirling {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ :=
  (supportedPermutations G k).card

/-- The number of supported oriented cycle partitions with exactly `k` blocks and
all marked vertices in distinct blocks. -/
noncomputable def graphicalRStirling {n : ℕ} (G : SimpleGraph (Fin n)) (R : Finset (Fin n))
    (k : ℕ) : ℕ :=
  ((supportedPermutations G k).filter (MarksSeparated R)).card

private theorem counts_eq_iff {n : ℕ} (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) (k : ℕ) :
    graphicalRStirling G R k = graphicalStirling G k ↔
      ∀ p ∈ supportedPermutations G k, MarksSeparated R p :=
  Finset.card_filter_eq_iff

private theorem part_add_card_le {n length : ℕ} (p : n.Partition) (h : length ∈ p.parts) :
    length + p.parts.card ≤ n + 1 := by
  have hrest : (p.parts.erase length).card ≤ (p.parts.erase length).sum := by
    simpa using
      (Multiset.card_nsmul_le_sum (s := p.parts.erase length) (a := (1 : ℕ))
        (fun _ hm => p.parts_pos (Multiset.erase_subset _ _ hm)))
  have hsum : length + (p.parts.erase length).sum = n := by
    simpa [p.parts_sum] using congrArg Multiset.sum (Multiset.cons_erase h)
  have hcard := Multiset.card_erase_add_one h
  omega

private theorem factor_length_add_cycleCount_le {n : ℕ} {c p : Perm (Fin n)}
    (hc : c ∈ p.cycleFactorsFinset) : c.support.card + cycleCount p ≤ n + 1 := by
  have hlength : c.support.card ∈ p.partition.parts := by
    rw [Perm.parts_partition]
    apply Multiset.mem_add.mpr
    left
    rw [Perm.cycleType_def]
    exact Multiset.mem_map.mpr ⟨c, hc, rfl⟩
  simpa only [cycleCount, Fintype.card_fin] using part_add_card_le p.partition hlength

/-- For `r = R.card ≥ 1`, the counts agree at every `r ≤ k ≤ n` exactly when every
supported nontrivial cycle of length at most `n - r + 1` contains at most one mark. -/
theorem problem_6_4 {n : ℕ} (G : SimpleGraph (Fin n)) (R : Finset (Fin n))
    (hr : 1 ≤ R.card) :
    (∀ k, R.card ≤ k → k ≤ n → graphicalRStirling G R k = graphicalStirling G k) ↔
      ¬ ∃ c : Perm (Fin n), c.IsCycle ∧ Supported G c ∧ c.support.card ≤ n - R.card + 1 ∧
        ∃ x ∈ R, ∃ y ∈ R, x ≠ y ∧ x ∈ c.support ∧ y ∈ c.support := by
  constructor
  · intro hall
    rintro ⟨c, hc, hcG, hlength, x, hx, y, hy, hxy, hxc, hyc⟩
    have hcount : cycleCount c = n - c.support.card + 1 := by
      simp [cycleCount, Perm.parts_partition, hc.cycleType]
    have hRn : R.card ≤ n := by simpa using R.card_le_univ
    have hcBound : c.support.card ≤ n := hlength.trans (by omega)
    have hcPos := hc.two_le_card_support
    have hk₁ : R.card ≤ cycleCount c := by omega
    have hk₂ : cycleCount c ≤ n := by omega
    have hmem : c ∈ supportedPermutations G (cycleCount c) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcG, rfl⟩
    have hmarked := (counts_eq_iff G R (cycleCount c)).mp (hall _ hk₁ hk₂) c hmem
    exact hxy (hmarked x hx y hy (hc.sameCycle (Perm.mem_support.mp hxc)
      (Perm.mem_support.mp hyc)))
  · intro hforbid k hk _
    apply (counts_eq_iff G R k).mpr
    intro p hp x hx y hy hxy
    by_contra hne
    have hxp : p x ≠ x := fun hfixed => hne (hxy.eq_of_left hfixed)
    let c := p.cycleOf x
    have hfactor : c ∈ p.cycleFactorsFinset :=
      Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hxp)
    obtain ⟨hc, hsuccessor⟩ := Perm.mem_cycleFactorsFinset_iff.mp hfactor
    have hpG : Supported G p ∧ cycleCount p = k := (Finset.mem_filter.mp hp).2
    have hcG : Supported G c := by
      intro v hv
      have heq := hsuccessor v (Perm.mem_support.mpr hv)
      rw [heq] at hv ⊢
      exact hpG.1 v hv
    have hlength := factor_length_add_cycleCount_le hfactor
    rw [hpG.2] at hlength
    exact hforbid ⟨c, hc, hcG, by omega, x, hx, y, hy, hne,
      (Perm.mem_support_cycleOf_iff' hxp).mpr (Perm.SameCycle.refl p x),
      (Perm.mem_support_cycleOf_iff' hxp).mpr hxy⟩

end D5.S3.Combinatorics.Graph.GraphicalStirling.YaqubiMirzavaziriV1
