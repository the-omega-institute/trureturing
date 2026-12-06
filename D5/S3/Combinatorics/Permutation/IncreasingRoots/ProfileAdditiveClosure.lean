/- GID: D5/S3/Combinatorics/Permutation/IncreasingRoots/ProfileAdditiveClosure
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/IncreasingRoots/ProfileAdditiveClosure
   mirror-E: none(waiver:general-structural-theorem)
   anchors: []
   utility: none
   digest: Two feasible increasing-root counts force every proper divisor count in their nonnegative additive span. -/

import D5.S3.Combinatorics.Permutation.IncreasingRoots.ExactClassification
import D5.S3.Combinatorics.SetFamily.HereditaryAdditive
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Additive closure of increasing-root profiles

The increasing subsets of the positions of a permutation form a hereditary family.
-/

namespace D5.S3.Combinatorics.Permutation.IncreasingRoots.ProfileAdditiveClosure

open D5.S3.Combinatorics.Permutation.IncreasingRoots
open scoped BigOperators
open private increasingRoot_iff_paper_fibers classSize from D5.S3.Combinatorics.Permutation.IncreasingRoots.ExactClassification

/-- Membership in the nonnegative additive span of two natural numbers. -/
def InPair (a b c : ℕ) : Prop :=
  ∃ u v : ℕ, u * a + v * b = c

private theorem root_iff_rectangles {n k : ℕ} (hn : 0 < n) (hk : 1 < k)
    (hkd : k ∣ n) (π : Equiv.Perm (Fin n)) :
    IncreasingRoot π k ↔ D5.S3.Combinatorics.SetFamily.HereditaryAdditive.UniformPartition {S | StrictMonoOn π S} k := by
  classical
  rw [increasingRoot_iff_paper_fibers hn]
  constructor
  · rintro ⟨_, _, label, hinc, hsize⟩
    let fibers (c : Fin k) : {i : Fin n // label i = c} ≃ Fin (n / k) :=
      Fintype.equivFinOfCardEq (by
        simpa [classSize, Fintype.card_subtype] using hsize c)
    let e := (Equiv.sigmaFiberEquiv label).symm.trans (Equiv.sigmaEquivProdOfEquiv fibers)
    let e' := e.trans (Equiv.prodCongr (Equiv.refl (Fin k))
      (finCongr (by rw [Fintype.card_fin] : n / k = Fintype.card (Fin n) / k)))
    refine ⟨e', fun j i hi l hl hil => ?_⟩
    exact hinc hil (hi.trans hl.symm)
  · rintro ⟨e, hrows⟩
    let label (i : Fin n) : Fin k := (e i).1
    refine ⟨by omega, hkd, label, ?_, fun j => ?_⟩
    · intro i l hil he
      exact hrows (label l) he rfl hil
    · let fiber : {i : Fin n // (e i).1 = j} ≃ Fin (Fintype.card (Fin n) / k) :=
        (e.subtypeEquiv (p := fun i => (e i).1 = j) (q := fun z => z.1 = j)
          (fun _ => Iff.rfl)).trans
          { toFun := fun z => z.1.2
            invFun := fun t => ⟨(j, t), rfl⟩
            left_inv := by rintro ⟨⟨i, t⟩, rfl⟩; rfl
            right_inv := fun _ => rfl }
      simpa [classSize, label, Fintype.card_subtype] using Fintype.card_congr fiber

/-- The hereditary Hall theorem applied to two feasible counts of an actual permutation. -/
theorem root_profile_of_pair {n a b c : ℕ} (π : Equiv.Perm (Fin n))
    (ha : a ∈ RootProfile π) (hb : b ∈ RootProfile π)
    (hc : 1 < c ∧ c < n ∧ c ∣ n) (hs : InPair a b c) : c ∈ RootProfile π := by
  obtain ⟨u, v, huv⟩ := hs
  have hn : 0 < n := by have := hc.2.1; omega
  let H : Set (Set (Fin n)) := { S | StrictMonoOn π S }
  have hH : ∀ ⦃A B : Set (Fin n)⦄, A ⊆ B → B ∈ H → A ∈ H :=
    fun _ _ h hB => hB.mono h
  have hfa := (root_iff_rectangles hn ha.1 ha.2.2.2.1 π).mp ha.2.2
  have hfb := (root_iff_rectangles hn hb.1 hb.2.2.2.1 π).mp hb.2.2
  let a' : Fin 2 → ℕ := ![a, b]
  let u' : Fin 2 → ℕ := ![u, v]
  have hfa' (i : Fin 2) : D5.S3.Combinatorics.SetFamily.HereditaryAdditive.UniformPartition H (a' i) := by
    fin_cases i
    · exact hfa
    · exact hfb
  have hsum : (∑ i, u' i * a' i) = c := by simpa [Fin.sum_univ_two, a', u'] using huv
  have hcard : c ∣ Fintype.card (Fin n) := by simpa using hc.2.2
  have he := D5.S3.Combinatorics.SetFamily.HereditaryAdditive.uniformPartition_of_sum (by simpa using hn) hH a' u' hfa' hcard hsum
  exact ⟨hc.1, hc.2.1, (root_iff_rectangles hn hc.1 hc.2.2 π).mpr he⟩

end D5.S3.Combinatorics.Permutation.IncreasingRoots.ProfileAdditiveClosure
