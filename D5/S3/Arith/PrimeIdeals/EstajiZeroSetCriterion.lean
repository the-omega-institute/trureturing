/- GID: D5/S3/Arith/PrimeIdeals/EstajiZeroSetCriterion
   generality: G
   mirror-B: D5/B/S3/Arith/PrimeIdeals/EstajiZeroSetCriterion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite principal intersection preserves a z-ideal under z-closure exactly when its generators vanish only at common zeros of the z-ideal. -/

import Mathlib.RingTheory.Ideal.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import D5.S3.Arith.PrimeIdeals.EstajiProblem61Refutation

open scoped BigOperators Topology

namespace D5.S3.Arith.PrimeIdeals.EstajiZeroSetCriterion

open EstajiProblem61Refutation (IsZIdeal zeroSet)

universe u

variable {X : Type u} [TopologicalSpace X]

private theorem zeroSet_subset_of_mem_span_singleton {f g : C(X, ℝ)}
    (hg : g ∈ Ideal.span ({f} : Set C(X, ℝ))) :
    zeroSet f ⊆ zeroSet g := by
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hg
  intro x hx
  change f x = 0 at hx
  change g x = 0
  rw [← ha, ContinuousMap.mul_apply, hx, mul_zero]

private theorem mem_zClosure_inf_iInf_span_singleton {k : ℕ}
    (Q : Ideal C(X, ℝ)) (hQ : IsZIdeal Q) (f : Fin k → C(X, ℝ)) (h : C(X, ℝ)) :
    (∃ g ∈ Q ⊓ ⨅ i, Ideal.span ({f i} : Set C(X, ℝ)), zeroSet g ⊆ zeroSet h) ↔
      h ∈ Q ∧ ∀ i, zeroSet (f i) ⊆ zeroSet h := by
  constructor
  · rintro ⟨g, hg, hgh⟩
    obtain ⟨hgQ, hgf⟩ := Ideal.mem_inf.mp hg
    exact ⟨hQ hgQ hgh, fun i =>
      (zeroSet_subset_of_mem_span_singleton (Ideal.mem_iInf.mp hgf i)).trans hgh⟩
  · rintro ⟨hhQ, hhf⟩
    let p : C(X, ℝ) := ∏ i, f i
    have hmem : h * p ∈ Q ⊓ ⨅ i, Ideal.span ({f i} : Set C(X, ℝ)) := by
      refine Ideal.mem_inf.mpr ⟨Q.mul_mem_right p hhQ, Ideal.mem_iInf.mpr fun i => ?_⟩
      apply (Ideal.span ({f i} : Set C(X, ℝ))).mul_mem_left h
      exact (Ideal.span ({f i} : Set C(X, ℝ))).prod_mem
        (Finset.mem_univ i) (Ideal.mem_span_singleton_self _)
    have hz : zeroSet (h * p) = zeroSet h := by
      ext x
      change (h * p) x = 0 ↔ h x = 0
      rw [ContinuousMap.mul_apply, mul_eq_zero]
      refine ⟨fun hx => hx.elim id (fun hp => ?_), Or.inl⟩
      change ((∏ i, f i) : C(X, ℝ)) x = 0 at hp
      rw [ContinuousMap.prod_apply] at hp
      obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hp
      exact hhf i hi
    exact ⟨h * p, hmem, hz.le⟩

/-- The z-closure of the intersection of a z-ideal with finitely many singleton spans equals
the z-ideal exactly when all generator zero sets lie in its common zero set.
z-理想与有限个主理想的交的 z-闭包等于原 z-理想，当且仅当各生成元的零点集
都包含于该 z-理想的公共零点集。 -/
theorem zClosure_inf_iInf_span_singleton_eq_iff {k : ℕ}
    (Q : Ideal C(X, ℝ)) (hQ : IsZIdeal Q) (f : Fin k → C(X, ℝ)) :
    Set.ofPred (fun h : C(X, ℝ) =>
      ∃ g ∈ Q ⊓ ⨅ i, Ideal.span ({f i} : Set C(X, ℝ)), zeroSet g ⊆ zeroSet h) =
        (Q : Set C(X, ℝ)) ↔
      (⋃ i, zeroSet (f i)) ⊆ {x | ∀ h ∈ Q, x ∈ zeroSet h} := by
  constructor
  · intro hEq x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    intro h hh
    have hmem : h ∈ (Q : Set C(X, ℝ)) := hh
    rw [← hEq] at hmem
    exact ((mem_zClosure_inf_iInf_span_singleton Q hQ f h).mp hmem).2 i hi
  · intro hZero
    ext h
    refine (mem_zClosure_inf_iInf_span_singleton Q hQ f h).trans ⟨And.left, fun hh => ?_⟩
    exact ⟨hh, fun i x hx => hZero (Set.mem_iUnion.mpr ⟨i, hx⟩) h hh⟩

end D5.S3.Arith.PrimeIdeals.EstajiZeroSetCriterion
