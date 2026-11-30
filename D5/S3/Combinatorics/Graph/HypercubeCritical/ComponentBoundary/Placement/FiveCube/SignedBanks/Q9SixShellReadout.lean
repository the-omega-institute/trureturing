import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SevenShellReadout
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SixShellCapacity

/-! The missing bank and the two mixed banks bound the actual chosen occupancy. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9SixShellReadout

open Finset Module
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open D5.S3.Combinatorics.Graph.HypercubeCritical (cubeBitVec)
open D5.S3.LinearAlgebra.DiagonalCodeShortening (shorten)
open Q9ChosenBankTransport (chosenSupport mem_chosenSupport_iff lift transverse)
open Q9CycleContactCapacity (vertex vertex_apply)
open Q9CycleShellCapacity (Label freeWords)
open Q9IsotropicHuang (parity)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9SevenShellCapacity (chosenAtOn allowedAtOn oppositeAtOn)
open Q9SixShellCapacity (inSix slots exteriorSlots six_slots_le_127)
open Q9TransverseEdgeProfile (bank)
open Q9TransverseSelfDual (code)
set_option linter.style.longLine false
open private count_range from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9CycleContactCapacity
open private decoded decoded_card packedVertex packedVertex_apply opposite_iff
  chosen_degree_eq_three allowed_of_mem normalized_shell_label from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SevenShellReadout
open private free from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9OppositeMixedParity
set_option linter.style.longLine true

private def chosenFibre (D : Finset (Q 9)) (p : Fin 16) : Finset (Fin 32) :=
  univ.filter fun u => vertex (p, u) ∈ D ∧ parity (vertex (p, u)) = false

private theorem card_chosenFibre (D : Finset (Q 9)) :
    (D.filter fun x => parity x = false).card = ∑ p : Fin 16, (chosenFibre D p).card := by
  let layer := univ.filter fun x : Fin 16 × Fin 32 =>
    vertex x ∈ D ∧ parity (vertex x) = false
  have hmap : layer.map vertex.toEmbedding = D.filter (fun x => parity x = false) := by
    ext x
    obtain ⟨v, rfl⟩ := vertex.surjective x
    rw [mem_map_equiv, vertex.symm_apply_apply]
    simp [layer]
  rw [← hmap, card_map]
  simp only [layer, card_filter, Fintype.sum_prod_type, chosenFibre]

private theorem sum_range_map (n : Nat) (f : Nat → Nat) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, Finset.sum_range_succ, ih]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
-- Use the two finite coordinate equivalences to count the actual chosen fibres.
open Classical in
/-- For the normalized six-bank shell, two shared banks and one empty exterior
bank bound the total chosen occupancy by 127. -/
theorem joint_capacity_le_127 {C D : Finset (Q 9)} {label : Label}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C)
    (hchosen : ∀ (p : Fin 16) (u : Fin 32), chosenAtOn inSix label.val p.val u.val = true ↔
      vertex (p, u) ∈ C ∧ parity (vertex (p, u)) = false)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hfree : ∀ T ∈ minimumDisplacements C D false 2, ¬ T ⊆ univ.map free)
    (haxis : ∀ i : Fin 4, ({0, transverse i} : Finset (Fin 9)) ∉
      minimumDisplacements C D false 2)
    (hne : label.val ≠ 0)
    (hmix : (univ.filter fun p : Fin 16 =>
      inSix p.val = true ∧ (chosenFibre D p).Nonempty).card ≤ 2)
    (q : Fin 16) (hq : inSix q.val = false) (hempty : chosenFibre D q = ∅) :
    (C.filter fun x => parity x = false).card +
      (D.filter fun x => parity x = false).card ≤ 127 := by
  let M := univ.filter fun p : Fin 16 => inSix p.val = true ∧ (chosenFibre D p).Nonempty
  let T := univ.filter fun p : Fin 16 => inSix p.val = false
  let f := fun p => (chosenFibre D p).card
  let g := fun p : Fin 16 => slots label.val p.val
  obtain ⟨hm, ht⟩ := six_slots_le_127 label hne
    (chosen_degree_eq_three (banks := inSix) hchosen hr hb)
  have hO (p : Fin 16) (u : Fin 32) (h : oppositeAtOn inSix label.val p.val u.val = true) :
      vertex (p, u) ∈ C := ((opposite_iff (banks := inSix) hchosen hr hb p u).mp h).1
  have hbound (p : Fin 16) : f p ≤ g p := by
    have hsub : chosenFibre D p ⊆ univ.filter
        (fun u : Fin 32 => allowedAtOn inSix label.val p.val u.val = true) := by
      intro u hu
      obtain ⟨hD, hpar⟩ := (mem_filter.mp hu).2
      exact mem_filter.mpr ⟨mem_univ _,
        allowed_of_mem (banks := inSix) (label := label) (p := p) (u := u)
          hchosen hO hsep hfree haxis hD hpar⟩
    have hle := card_le_card hsub
    rw [card_filter, ← count_range] at hle
    exact hle
  have hsumD : (D.filter fun x => parity x = false).card =
      (∑ p ∈ M, f p) + ∑ p ∈ T, f p := by
    rw [card_chosenFibre]
    change ∑ p, f p = _
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    cases hp : inSix p.val
    · simp
    · by_cases hn : (chosenFibre D p).Nonempty
      · simp [hn]
      · have hz : f p = 0 := by
          change (chosenFibre D p).card = 0
          rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
        simp [hn, hz]
  have hsumC : (C.filter fun x => parity x = false).card =
      (List.range 512).countP (fun x => chosenAtOn inSix label.val (x / 32) (x % 32)) := by
    have hC : C.filter (fun x => parity x = false) = decoded (chosenAtOn inSix label.val) := by
      ext x
      obtain ⟨v, rfl⟩ := packedVertex.surjective x
      rw [decoded, mem_map_equiv, packedVertex.symm_apply_apply]
      simp only [mem_filter, mem_univ, true_and, packedVertex_apply]
      exact (hchosen _ _).symm
    rw [hC, decoded_card]
  have hm' : ∑ p ∈ M, f p ≤ 2 :=
    calc
      _ ≤ ∑ _p ∈ M, 1 := sum_le_sum fun p hp =>
        (hbound p).trans (hm p (mem_filter.mp hp).2.1)
      _ = M.card := by simp
      _ ≤ 2 := hmix
  have hqT : q ∈ T := mem_filter.mpr ⟨mem_univ _, hq⟩
  have hq0 : f q = 0 := by simp [f, hempty]
  have hsums : ∑ p ∈ T, g p = exteriorSlots (slots label.val) := by
    rw [sum_filter, exteriorSlots, sum_range_map]
    apply sum_congr rfl
    intro p _
    cases hp : inSix p.val <;> simp [g]
  have houter : (∑ p ∈ T, f p) + g q ≤ exteriorSlots (slots label.val) := by
    rw [← hsums, ← sum_erase_add T f hqT, hq0, add_zero, ← sum_erase_add T g hqT]
    exact Nat.add_le_add_right (sum_le_sum fun p _ => hbound p) _
  have h := ht q hq
  change _ + _ + _ ≤ 127 + g q at h
  rw [hsumC, hsumD]
  omega

#print axioms joint_capacity_le_127

private theorem nonempty_chosenFibre (D : Finset (Q 9)) (p : Fin 16) :
    (chosenFibre D p).Nonempty ↔ cubeBitVec 4 (BitVec.ofFin p) ∈ chosenSupport D false := by
  rw [mem_chosenSupport_iff]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨hm, hp⟩ := (mem_filter.mp hu).2
    rw [vertex_apply] at hm hp
    exact ⟨_, hm, hp⟩
  · rintro ⟨v, hm, hp⟩
    obtain ⟨u, rfl⟩ := (cubeBitVec 5).surjective v
    refine ⟨u.toFin, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    change lift (cubeBitVec 5 u) (cubeBitVec 4 (BitVec.ofFin p)) ∈ D ∧
      parity (lift (cubeBitVec 5 u) (cubeBitVec 4 (BitVec.ofFin p))) = false
    exact ⟨hm, hp⟩

open Classical in
/-- At a mixed origin, a rank-one six-bank support and a missing bank bound
the joint chosen layer by 127 vertices. -/
theorem normalized_six_capacity {C D : Finset (Q 9)}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C)
    (hline : finrank (ZMod 3) (shorten code (chosenSupport C false)) = 1)
    (hs : ∀ p : Fin 16, cubeBitVec 4 (BitVec.ofFin p) ∈ chosenSupport C false ↔
      inSix p.val = true)
    (hanchor : lift (fun _ => false) (cubeBitVec 4 0) ∈ bank D transverse false (cubeBitVec 4 0))
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hfree : ∀ T ∈ minimumDisplacements C D false 2, ¬ T ⊆ univ.map free)
    (haxis : ∀ i : Fin 4, ({0, transverse i} : Finset (Fin 9)) ∉
      minimumDisplacements C D false 2)
    (hmixed : (chosenSupport C false ∩ chosenSupport D false).card ≤ 2)
    (hmissing : ∃ p : Q 4, p ∉ chosenSupport C false ∪ chosenSupport D false) :
    (C.filter fun x => parity x = false).card + (D.filter fun x => parity x = false).card ≤ 127 := by
  obtain ⟨label, hne, hchosen⟩ := normalized_shell_label hr hb hline hs
    (by decide +kernel) hanchor hsep hfree
  let e : Fin 16 ≃ Q 4 := (BitVec.equivFin (m := 4)).symm.toEquiv.trans (cubeBitVec 4)
  let M := univ.filter fun p : Fin 16 => inSix p.val = true ∧ (chosenFibre D p).Nonempty
  have hM : M.map e.toEmbedding = chosenSupport C false ∩ chosenSupport D false := by
    ext p
    obtain ⟨p, rfl⟩ := e.surjective p
    rw [mem_map_equiv, e.symm_apply_apply, mem_inter]
    change p ∈ M ↔ cubeBitVec 4 (BitVec.ofFin p) ∈ chosenSupport C false ∧
      cubeBitVec 4 (BitVec.ofFin p) ∈ chosenSupport D false
    simp only [M, mem_filter, mem_univ, true_and, nonempty_chosenFibre, hs]
  have hMcard : M.card ≤ 2 := by rw [← card_map e.toEmbedding, hM]; exact hmixed
  obtain ⟨q, hq⟩ := hmissing
  obtain ⟨q, rfl⟩ := e.surjective q
  have hC : inSix q.val = false := Bool.eq_false_iff.mpr
    (fun h => hq (mem_union_left _ ((hs q).mpr h)))
  have hD : chosenFibre D q = ∅ := not_nonempty_iff_eq_empty.mp
    (fun h => hq (mem_union_right _ ((nonempty_chosenFibre D q).mp h)))
  exact joint_capacity_le_127 hr hb hchosen hsep hfree haxis hne hMcard q hC hD

#print axioms normalized_six_capacity

end Q9SixShellReadout
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
