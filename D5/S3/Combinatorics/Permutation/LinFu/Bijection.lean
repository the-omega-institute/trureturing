/- GID: D5/S3/Combinatorics/Permutation/LinFu/Bijection
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/Bijection
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: One all-order bijection jointly preserves the four statistics of Lin and Fu Conjecture 4.2. -/

/-
admission_basis: open-problem-resolution
linFuEquiv_statistics
  proof_shape: content
  escape_witness: linFuEquiv_statistics
linFu_conjecture_4_2
  proof_shape: content
  escape_witness: linFuEquiv_statistics
Direct frozen dependencies: none
-/

import D5.S3.Combinatorics.Permutation.LinFu.Recursion.PermutationTreeEquivalence
import D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.RightMinima
import D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.MaximumSites
import D5.S3.Combinatorics.Permutation.LinFu.InversionSequences.DistinctValues

/-! One all-order bijection jointly preserves the four statistics of Lin and Fu Conjecture 4.2. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu
open Callan Callan.Inversion110


/-- The same map and inverse realize all four coordinates of Lin–Fu Conjecture 4.2. -/
noncomputable def linFuEquiv (n : Nat) : Avoiders n ≃ Sequences n :=
  (permutationTreeEquiv n).trans (treeEquiv n).symm

theorem linFuEquiv_statistics {n : Nat} (p : Avoiders n) :
    let e := (linFuEquiv n p).1
    (rmin p.1.1, lmin p.1.1, rmax p.1.1, asc p.1.1) =
      (e.count 0, maxCount e, strictRmin e, repeatCount e) := by
  intro e
  let t := permutationTreeEquiv n p
  let x := linFuEquiv n p
  have ht : treeEquiv n x = t := (treeEquiv n).apply_symm_apply t
  have hm : Matches 0 p (treeEquiv n x) := ht ▸ permutationTreeEquiv_matches p
  have hr := (treeEquiv_root_degree x).symm.trans (hm.degree rfl)
  have hl := (treeEquiv_maxCount x).symm.trans hm.depth
  have hc := (treeEquiv_strictRmin_C_zero x).symm.trans hm.maxima
  have ha := (treeEquiv_repeatCount x).symm.trans hm.leaves
  exact congrArg₂ Prod.mk hr.symm (congrArg₂ Prod.mk hl.symm (congrArg₂ Prod.mk hc.symm ha.symm))


/-- Every order has a single bijection preserving the published quadruple jointly. -/
theorem linFu_conjecture_4_2 (n : Nat) :
    ∃ f : Avoiders n ≃ Sequences n, ∀ p,
      (rmin p.1.1, lmin p.1.1, rmax p.1.1, asc p.1.1) =
        ((f p).1.count 0, maxCount (f p).1, strictRmin (f p).1, repeatCount (f p).1) :=
  ⟨linFuEquiv n, linFuEquiv_statistics⟩

end D5.S3.Combinatorics.Permutation.LinFu
