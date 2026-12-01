/- GID: D5/S3/Combinatorics/MeeussenHermite/SupportBound
   generality: G
   mirror-B: D5/B/S3/Combinatorics/MeeussenHermite/SupportBound
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Every active axis of a forced skeleton is spanned by the incidence vectors of its quadratic nodes, so a nonempty skeleton has strictly more nodes than active axes. -/

/-
proof_shape: activeAxes_le_forced, activeAxes_lt_card: content
admission_basis: escape-witness (issue #37598)
escape_witness: activeAxes_le_forced constructs a spanning family for the active coordinate vectors from all three degree-two divisors of a degree-three node, allowing repeated axes. activeAxes_lt_card counts an additional higher node.
Direct mathematical dependency: IdealCount.
Utility: general uniform identities and constructive equivalences, no computational instance, checker, reduction or certified numerical bound.
-/

import D5.S3.Combinatorics.MeeussenHermite.IdealCount
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Module

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.MeeussenHermite

open Finset Multiset
open scoped BigOperators

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Axes appearing with positive multiplicity in the skeleton. -/
noncomputable def activeAxes (K : Finset (Multiset α)) : Finset α :=
  K.biUnion Multiset.toFinset

/-- The forced degree-two part, counted with loops. -/
noncomputable def forcedQuadratics (K : Finset (Multiset α)) : Finset (Multiset α) :=
  K.filter fun x => x.card = 2

omit [DecidableEq α] [Fintype α] in
private theorem triple_over_axis {s : Multiset α} (h : 3 ≤ s.card)
    {i : α} (hi : i ∈ s) :
    ∃ j k : α, (i ::ₘ j ::ₘ k ::ₘ 0 : Multiset α) ≤ s := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hi
  have ht : 2 ≤ t.card := by simpa using h
  obtain ⟨j, hj⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < t.card)
  obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hj
  have hu : 0 < u.card := by simp only [Multiset.card_cons] at ht; omega
  obtain ⟨k, hk⟩ := Multiset.card_pos_iff_exists_mem.mp hu
  obtain ⟨v, rfl⟩ := Multiset.exists_cons_of_mem hk
  exact ⟨j, k, Multiset.cons_le_cons _ (Multiset.cons_le_cons _ (Multiset.cons_le_cons _ (zero_le _)))⟩

private def incidence (s : Multiset α) : α → ℚ :=
  fun a => s.count a

omit [Fintype α] in
private theorem incidence_pair (i j : α) :
    incidence (i ::ₘ j ::ₘ 0) = Pi.single i (1 : ℚ) + Pi.single j 1 := by
  ext a
  simp [incidence, Multiset.count_cons, Multiset.count_singleton, Pi.single_apply, eq_comm, add_comm]

/-- Loop and triangle incidence identities prove that the number of forced
    quadratic nodes is at least the number of active labelled axes. -/
theorem activeAxes_le_forced (K : Finset (Multiset α)) (hK : IsSkeleton K) :
    (activeAxes K).card ≤ (forcedQuadratics K).card := by
  classical
  let Q := (forcedQuadratics K).image incidence
  let V := Submodule.span ℚ (Q : Set (α → ℚ))
  have hsingle : ∀ i ∈ activeAxes K, Pi.single i (1 : ℚ) ∈ V := by
    intro i hi
    obtain ⟨x, hx, hix⟩ := mem_biUnion.mp hi
    have hx' : x ∈ skeleton K := hK.2.symm ▸ hx
    have hh : x ∈ K ∧ ∃ y ∈ K, 3 ≤ y.card ∧ x ≤ y := by simpa [skeleton] using hx'
    obtain ⟨_, y, hy, hy3, hxy⟩ := hh
    obtain ⟨j, k, htri⟩ := triple_over_axis hy3
      (Multiset.mem_of_le hxy (Multiset.mem_toFinset.mp hix))
    have hpair (a b : α) (hab : (a ::ₘ b ::ₘ 0 : Multiset α) ≤ y) :
        Pi.single a (1 : ℚ) + Pi.single b 1 ∈ V := by
      rw [← incidence_pair]
      apply Submodule.subset_span
      exact mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨(hK.1 y hy).2 _ hab (by simp), by simp⟩, rfl⟩
    have hij := hpair i j ((Multiset.cons_le_cons _ (Multiset.cons_le_cons _ (zero_le _))).trans htri)
    have hik := hpair i k ((Multiset.cons_le_cons _ (Multiset.le_cons_self _ _)).trans htri)
    have hjk := hpair j k ((Multiset.le_cons_self _ _).trans htri)
    have hh := V.sub_mem (V.add_mem hij hik) hjk
    have hh' := V.smul_mem (1 / 2 : ℚ) hh
    convert hh' using 1
    module
  let f : ↥(activeAxes K) → V := fun i => ⟨Pi.single i.val 1, hsingle i.val i.property⟩
  have hl : LinearIndependent ℚ f := by
    apply LinearIndependent.of_comp V.subtype
    convert (Pi.basisFun ℚ α).linearIndependent.comp
      (fun i : ↥(activeAxes K) => i.val) Subtype.val_injective using 1
    funext i
    simp [f, Pi.basisFun_apply]
  have hdim : (activeAxes K).card ≤ Module.finrank ℚ V := by
    simpa using hl.fintype_card_le_finrank
  exact hdim.trans ((finrank_span_finset_le_card Q).trans (card_image_le))

/-- A nonempty forced skeleton has at least one higher-degree node in
    addition to its forced quadratic nodes. -/
theorem activeAxes_lt_card (K : Finset (Multiset α)) (hK : IsSkeleton K)
    (hne : K.Nonempty) : (activeAxes K).card < K.card := by
  obtain ⟨x, hx⟩ := hne
  have hx' : x ∈ skeleton K := hK.2.symm ▸ hx
  classical
  have hh : x ∈ K ∧ ∃ y ∈ K, 3 ≤ y.card ∧ x ≤ y := by simpa [skeleton] using hx'
  obtain ⟨_, y, hy, hy3, _⟩ := hh
  have hlt : (forcedQuadratics K).card < K.card := by
    apply Finset.card_lt_card
    apply ssubset_iff_subset_ne.mpr
    refine ⟨Finset.filter_subset _ _, fun he => ?_⟩
    have h := (Finset.mem_filter.mp (show y ∈ forcedQuadratics K from he.symm ▸ hy)).2
    omega
  exact (activeAxes_le_forced K hK).trans_lt hlt

end D5.S3.Combinatorics.MeeussenHermite
