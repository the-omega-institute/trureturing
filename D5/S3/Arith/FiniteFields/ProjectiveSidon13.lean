/- GID: D5/S3/Arith/FiniteFields/ProjectiveSidon13
   generality: I
   mirror-B: D5/B/S3/Arith/FiniteFields/ProjectiveSidon13
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Field.ZMod, mathlib/module/Mathlib.Data.Finset.Powerset]
   utility: kind=checker; basis=terminal=gid:D5/S3/Arith/FiniteFields/ProjectiveSidon13.result; instance=D5/S3/Arith/FiniteFields/ProjectiveSidon13.certificate_valid; result=D5/S3/Arith/FiniteFields/ProjectiveSidon13.result
   digest: The largest projective 2-Sidon set over the field with thirteen elements has size five. -/

import D5.S3.Arith.FiniteFields.ProjectiveSidon
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod

/-! # Projective 2-Sidon sets over the field with thirteen elements

The case `q = 13`, `h = 2` of
[Nagy and Weiner, Problem 6.4](https://arxiv.org/html/2610.28541v1#S6.Thmtheorem4).
Admissible pairs form a matching, so every set of size at most five qualifies.
A finite check excludes each six-element set containing zero and one, which
suffices by affine normalization.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.FiniteFields.ProjectiveSidon13

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

private abbrev F := ZMod 13

/-- The affine projective 2-Sidon property over the field with thirteen elements. -/
def IsProjectiveTwoSidon (s : Finset (ZMod 13)) : Prop :=
  ProjectiveSidon.IsProjectiveTwoSidon s

open ProjectiveSidon (equation equation_comm solutionPairs mem_solutionPairs rejects
  card_le_of_certificate)

private theorem partner_unique {a b c u v w : F} (hd : b ^ 2 - a * c ≠ 0)
    (hv : equation a b c u v = 0) (hw : equation a b c u w = 0) : v = w := by
  have hlinear (x : F) : equation a b c u x = (a * u + b) * x + (b * u + c) := by
    unfold equation
    ring
  rw [hlinear] at hv hw
  have hcoef : a * u + b ≠ 0 := by
    intro h
    have hc : b * u + c = 0 := by simpa [h] using hv
    apply hd
    calc
      b ^ 2 - a * c = b * (a * u + b) - a * (b * u + c) := by ring
      _ = 0 := by simp [h, hc]
  exact mul_left_cancel₀ hcoef (add_right_cancel (hv.trans hw.symm))

private theorem solution_at_endpoint {s t : Finset F} {a b c x : F}
    (ht : t ∈ solutionPairs s a b c) (hx : x ∈ t) :
    ∃ y : F, t = {x, y} ∧ equation a b c x y = 0 := by
  obtain ⟨u, v, _, _, _, rfl, hz⟩ := mem_solutionPairs.mp ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | hx
  · exact ⟨v, rfl, hz⟩
  · subst x
    exact ⟨u, Finset.pair_comm u v, (equation_comm a b c v u).trans hz⟩

private theorem sidon_of_card_le_five (s : Finset F) (hs : s.card ≤ 5) :
    IsProjectiveTwoSidon s := by
  intro a b c hd
  let pairs := solutionPairs s a b c
  have hdis : (pairs : Set (Finset F)).PairwiseDisjoint id := by
    intro t ht r hr hne
    apply Finset.disjoint_left.mpr
    intro x hxt hxr
    obtain ⟨y, hty, hy⟩ := solution_at_endpoint ht hxt
    obtain ⟨z, hrz, hz⟩ := solution_at_endpoint hr hxr
    apply hne
    rw [hty, hrz, partner_unique hd hy hz]
  have hsub : pairs.biUnion id ⊆ s := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨u, v, hu, hv, _, rfl, _⟩ := mem_solutionPairs.mp ht
    simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hxt
    rcases hxt with rfl | rfl
    · exact hu
    · exact hv
  have hpaircard : ∀ t ∈ pairs, (id t : Finset F).card = 2 := by
    intro t ht
    obtain ⟨u, v, _, _, hne, rfl, _⟩ := mem_solutionPairs.mp ht
    exact Finset.card_pair hne
  have hle := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdis, Finset.sum_const_nat hpaircard] at hle
  change pairs.card ≤ 2
  omega

private def remaining : List F := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

private theorem remaining_univ :
    (remaining : Multiset F) = (((Finset.univ : Finset F).erase 0).erase 1).val := by
  decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 5000 in
private theorem certificate_valid :
    ((remaining.sublistsLen 4).all fun l => rejects (0 :: 1 :: l)) = true := by
  decide +kernel

/-- The maximum size is five. Every set of size at most five qualifies. -/
theorem result :
    ({0, 1, 2, 3, 4} : Finset (ZMod 13)).card = 5 ∧
      ∀ s : Finset (ZMod 13), IsProjectiveTwoSidon s ↔ s.card ≤ 5 := by
  exact ⟨by decide +kernel, fun s =>
    ⟨card_le_of_certificate remaining 4 remaining_univ certificate_valid s, sidon_of_card_le_five s⟩⟩

end D5.S3.Arith.FiniteFields.ProjectiveSidon13
