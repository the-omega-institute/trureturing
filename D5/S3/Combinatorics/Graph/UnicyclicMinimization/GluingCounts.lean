/- GID: D5/S3/Combinatorics/Graph/UnicyclicMinimization/GluingCounts
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Counts connected sets and cut vertices for one-point gluing. -/

import D5.S3.Combinatorics.Graph.UnicyclicMinimization.OnePointGluing

open SimpleGraph

namespace D5.S3.Combinatorics.Graph.UnicyclicMinimization

/-- Nonempty connected induced sets satisfying a prescribed condition. -/
abbrev ConnectedSets {V : Type*} (G : SimpleGraph V) (P : Set V → Prop) :=
  {S : Set V // (G.induce S).Connected ∧ P S}

noncomputable def connectedSetsCard {V : Type*} (G : SimpleGraph V) (P : Set V → Prop) :=
  Nat.card (ConnectedSets G P)

noncomputable def rootedCount {V : Type*} (G : SimpleGraph V) (v : V) :=
  connectedSetsCard G (fun S => v ∈ S)

theorem connectedSetCount_eq {V : Type*} (G : SimpleGraph V) :
    connectedSetCount G = connectedSetsCard G (fun _ => True) :=
  Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (by simp))

theorem connectedSetsCard_partition {V : Type*} [Finite V] (G : SimpleGraph V)
    (P Q : Set V → Prop) :
    connectedSetsCard G P = connectedSetsCard G (fun S => P S ∧ Q S) +
      connectedSetsCard G (fun S => P S ∧ ¬ Q S) := by
  classical
  let e := Equiv.sumCompl (α := ConnectedSets G P) (fun S => Q S.val)
  let f (R : Set V → Prop) : {S : ConnectedSets G P // R S.val} ≃
      ConnectedSets G (fun S => P S ∧ R S) :=
    { toFun := fun S => ⟨S.val.val, S.val.property.1, S.val.property.2, S.property⟩
      invFun := fun S => ⟨⟨S.val, S.property.1, S.property.2.1⟩, S.property.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr (e.symm.trans (Equiv.sumCongr (f Q) (f (fun S => ¬ Q S))))).trans
    Nat.card_sum

theorem connectedSetsCard_congr {V : Type*} {G : SimpleGraph V}
    {P Q : Set V → Prop} (h : ∀ S, P S ↔ Q S) :
    connectedSetsCard G P = connectedSetsCard G Q :=
  Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (fun S => and_congr_right'
    (h S)))

theorem connectedSetsCard_empty {V : Type*} {G : SimpleGraph V} {P : Set V → Prop}
    (h : ∀ S, P S → False) : connectedSetsCard G P = 0 := by
  have : IsEmpty (ConnectedSets G P) := ⟨fun S => h S.val S.property.2⟩
  simp [connectedSetsCard]

theorem rootedCount_pos {V : Type*} [Finite V] (G : SimpleGraph V) (v : V) :
    0 < rootedCount G v := by
  have : Nonempty (ConnectedSets G (fun S => v ∈ S)) := by
    refine ⟨⟨{v}, ?_, rfl⟩⟩
    apply (connected_iff_exists_forall_reachable (G := _)).mpr
    refine ⟨⟨v, rfl⟩, fun ⟨w, hw⟩ => ?_⟩
    obtain rfl : w = v := hw
    exact Reachable.rfl
  exact Nat.card_pos

theorem one_lt_rootedCount {V : Type*} [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (v : V) : 1 < rootedCount G v := by
  let univ : ConnectedSets G (fun S => v ∈ S) :=
    ⟨Set.univ, G.induceUnivIso.connected_iff.mpr hG, trivial⟩
  let single : ConnectedSets G (fun S => v ∈ S) := ⟨{v}, by
    apply (connected_iff_exists_forall_reachable (G := _)).mpr
    refine ⟨⟨v, rfl⟩, fun ⟨w, hw⟩ => ?_⟩
    obtain rfl : w = v := hw
    exact Reachable.rfl, rfl⟩
  obtain ⟨w, hw⟩ := exists_ne v
  have hne : univ ≠ single := by
    intro h
    have hs : (Set.univ : Set V) = {v} := congrArg Subtype.val h
    exact hw (show w ∈ ({v} : Set V) from hs ▸ (Set.mem_univ w : w ∈ (Set.univ : Set V)))
  have : Nontrivial (ConnectedSets G (fun S => v ∈ S)) := ⟨⟨univ, single, hne⟩⟩
  classical
  let := Fintype.ofFinite (ConnectedSets G (fun S => v ∈ S))
  change 1 < Nat.card (ConnectedSets G (fun S => v ∈ S))
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

namespace OnePoint

variable {A B X : Type*} (p : OnePoint A B X)
variable (H : SimpleGraph A) (K : SimpleGraph B)

private theorem preimage_union_left {L : Set A} {R : Set B}
    (ha : p.a ∈ L ↔ p.b ∈ R) :
    p.left ⁻¹' (p.left '' L ∪ p.right '' R) = L := by
  ext x
  constructor
  · rintro (⟨y, hy, he⟩ | ⟨z, hz, he⟩)
    · exact p.left.injective he ▸ hy
    · obtain ⟨rfl, rfl⟩ := (p.identify x z).mp he.symm
      exact ha.mpr hz
  · intro hx
    exact Or.inl ⟨x, hx, rfl⟩

private theorem preimage_union_right {L : Set A} {R : Set B}
    (ha : p.a ∈ L ↔ p.b ∈ R) :
    p.right ⁻¹' (p.left '' L ∪ p.right '' R) = R := by
  simpa only [swap, Set.union_comm] using p.swap.preimage_union_left ha.symm

private theorem union_preimages (S : Set X) :
    p.left '' (p.left ⁻¹' S) ∪ p.right '' (p.right ⁻¹' S) = S := by
  apply Set.Subset.antisymm
  · exact Set.union_subset (Set.image_preimage_subset _ _) (Set.image_preimage_subset _ _)
  · intro v hv
    rcases p.cover v with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl ⟨x, hv, rfl⟩
    · exact Or.inr ⟨y, hv, rfl⟩

/-- For sets containing the common root, restriction to the two pieces is
inverse to union. The extra condition is imposed on the left restriction. -/
noncomputable def rootedEquiv (P : Set A → Prop) :
    ConnectedSets (p.graph H K) (fun S => P (p.left ⁻¹' S) ∧ p.left p.a ∈ S) ≃
      ConnectedSets H (fun L => P L ∧ p.a ∈ L) × ConnectedSets K (fun R => p.b ∈ R) where
  toFun S := by
    have hl := S.property.2.2
    have hr : p.right p.b ∈ S.val := p.root_eq ▸ hl
    exact ⟨⟨_, p.connected_left H K S.property.1 ⟨p.a, hl⟩, S.property.2⟩,
      ⟨_, p.connected_right H K S.property.1 ⟨p.b, hr⟩, hr⟩⟩
  invFun LR := by
    obtain ⟨⟨L, hL, hP, ha⟩, ⟨R, hR, hb⟩⟩ := LR
    let S := p.left '' L ∪ p.right '' R
    have hleft : p.left ⁻¹' S = L := p.preimage_union_left (iff_of_true ha hb)
    have hright : p.right ⁻¹' S = R := p.preimage_union_right (iff_of_true ha hb)
    have hroot : p.left p.a ∈ S := Or.inl ⟨p.a, ha, rfl⟩
    exact ⟨S, p.connected_of_root H K hroot (hleft.symm ▸ hL) (hright.symm ▸ hR),
      hleft.symm ▸ hP, hroot⟩
  left_inv S := Subtype.ext (p.union_preimages S.val)
  right_inv := by
    rintro ⟨⟨L, hL, hP, ha⟩, ⟨R, hR, hb⟩⟩
    exact Prod.ext (Subtype.ext (p.preimage_union_left (iff_of_true ha hb)))
      (Subtype.ext (p.preimage_union_right (iff_of_true ha hb)))

/-- Sets avoiding the right piece are exactly left-side connected sets
avoiding the root. -/
noncomputable def leftOnlyEquiv (P : Set A → Prop) :
    ConnectedSets (p.graph H K)
      (fun S => P (p.left ⁻¹' S) ∧ ¬ (p.right ⁻¹' S).Nonempty) ≃
      ConnectedSets H (fun L => P L ∧ p.a ∉ L) where
  toFun S := by
    have hr := S.property.2.2
    have hl : (p.left ⁻¹' S.val).Nonempty := by
      obtain ⟨⟨v, hv⟩⟩ := S.property.1.nonempty
      rcases p.cover v with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact ⟨x, hv⟩
      · exact (hr ⟨y, hv⟩).elim
    exact ⟨_, p.connected_left H K S.property.1 hl, S.property.2.1,
      fun ha => hr ⟨p.b, show p.right p.b ∈ _ from p.root_eq ▸ (show p.left p.a ∈ S.val from ha)⟩⟩
  invFun L := by
    let S := p.left '' L.val
    have hl : p.left ⁻¹' S = L.val := Set.preimage_image_eq _ p.left.injective
    have hr : ¬ (p.right ⁻¹' S).Nonempty := by
      rintro ⟨y, x, hx, he⟩
      exact L.property.2.2 ((p.identify x y).mp he |>.1 ▸ hx)
    exact ⟨S, p.connected_left_only H K (hl.symm ▸ L.property.1) hr,
      hl.symm ▸ L.property.2.1, hr⟩
  left_inv S := by
    apply Subtype.ext
    change p.left '' (p.left ⁻¹' S.val) = S.val
    conv_rhs => rw [← p.union_preimages S.val]
    rw [Set.not_nonempty_iff_eq_empty.mp S.property.2.2,
      Set.image_empty, Set.union_empty]
  right_inv L := Subtype.ext (Set.preimage_image_eq _ p.left.injective)

private theorem rootedPart_card (P : Set A → Prop) :
    connectedSetsCard (p.graph H K) (fun S => P (p.left ⁻¹' S) ∧ p.left p.a ∈ S) =
      connectedSetsCard H (fun S => P S ∧ p.a ∈ S) * rootedCount K p.b :=
  (Nat.card_congr (p.rootedEquiv H K P)).trans (Nat.card_prod _ _)

/-- A condition forcing the left restriction to be nonempty admits the
rooted product on sets containing the root and a left-only term on the rest. -/
theorem card_with_left [Finite X] (P : Set A → Prop)
    (hP : ∀ S, P S → S.Nonempty) :
    connectedSetsCard (p.graph H K) (fun S => P (p.left ⁻¹' S)) =
      connectedSetsCard H (fun S => P S ∧ p.a ∈ S) * rootedCount K p.b +
      connectedSetsCard H (fun S => P S ∧ p.a ∉ S) := by
  rw [connectedSetsCard_partition _ _ (fun S => p.left p.a ∈ S),
    p.rootedPart_card H K P]
  congr 1
  apply Nat.card_congr
  refine (Equiv.subtypeEquiv (Equiv.refl _) ?_).trans (p.leftOnlyEquiv H K P)
  intro S
  refine ⟨fun ⟨h, hS, hr⟩ => ⟨h, hS, fun hright => hr
    (p.root_mem_of_connected H K h (hP _ hS) hright)⟩, fun ⟨h, hS, hr⟩ =>
    ⟨h, hS, fun ha => hr ⟨p.b, show p.right p.b ∈ _ from p.root_eq ▸ ha⟩⟩⟩

theorem rootedCount_left [Finite X] (v : A) :
    rootedCount (p.graph H K) (p.left v) =
      connectedSetsCard H (fun S => v ∈ S ∧ p.a ∈ S) * rootedCount K p.b +
      connectedSetsCard H (fun S => v ∈ S ∧ p.a ∉ S) :=
  p.card_with_left H K (fun S => v ∈ S) (fun _ hv => ⟨v, hv⟩)

theorem rootedCount_root [Finite X] :
    rootedCount (p.graph H K) (p.left p.a) = rootedCount H p.a * rootedCount K p.b := by
  have h0 : connectedSetsCard H (fun S => p.a ∈ S ∧ p.a ∉ S) = 0 :=
    connectedSetsCard_empty (fun _ h => h.2 h.1)
  rw [p.rootedCount_left H K p.a, h0, add_zero]
  exact congrArg (· * rootedCount K p.b)
    (connectedSetsCard_congr (fun _ => and_self_iff))

private theorem avoidingRoot_card [Finite X] :
    connectedSetsCard (p.graph H K) (fun S => True ∧ p.left p.a ∉ S) =
      connectedSetsCard H (fun S => p.a ∉ S) + connectedSetsCard K (fun S => p.b ∉ S) := by
  rw [connectedSetsCard_partition _ _ (fun S => ¬ (p.right ⁻¹' S).Nonempty)]
  congr 1
  · apply Nat.card_congr
    refine (Equiv.subtypeEquiv (Equiv.refl _) ?_).trans
      ((p.leftOnlyEquiv H K (fun _ => True)).trans
        (Equiv.subtypeEquiv (Equiv.refl _) (by simp)))
    intro S
    refine ⟨fun ⟨h, _, hr⟩ => ⟨h, trivial, hr⟩,
      fun ⟨h, _, hr⟩ => ⟨h, ⟨trivial, fun ha => hr ⟨p.b, show p.right p.b ∈ _ from p.root_eq ▸ ha⟩⟩, hr⟩⟩
  · apply Nat.card_congr
    refine (Equiv.subtypeEquiv (Equiv.refl _) ?_).trans
      ((p.swap.leftOnlyEquiv K H (fun _ => True)).trans
        (Equiv.subtypeEquiv (Equiv.refl _) (by simp [swap])))
    intro S
    rw [p.swap_graph H K]
    refine ⟨fun ⟨h, ⟨_, ha⟩, hr⟩ => ⟨h, trivial, fun hl =>
      ha (p.root_mem_of_connected H K h hl (not_not.mp hr))⟩, fun ⟨h, _, hl⟩ =>
      ⟨h, ⟨trivial, fun ha => hl ⟨p.a, ha⟩⟩, fun hr => ?_⟩⟩
    obtain ⟨⟨v, hv⟩⟩ := h.nonempty
    rcases p.cover v with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact hl ⟨x, hv⟩
    · exact hr ⟨y, hv⟩

/-- Unrooted sets avoiding the seam lie in one side. Sets containing it
come from two independently chosen rooted sets. -/
theorem connectedSetCount_graph [Finite X] :
    connectedSetCount (p.graph H K) =
      rootedCount H p.a * rootedCount K p.b +
        connectedSetsCard H (fun S => p.a ∉ S) + connectedSetsCard K (fun S => p.b ∉ S) := by
  rw [connectedSetCount_eq, connectedSetsCard_partition _ _ (fun S => p.left p.a ∈ S),
    p.avoidingRoot_card H K, ← add_assoc]
  congr 1
  congr 1
  exact (connectedSetsCard_congr (fun _ => ⟨And.right, fun h => ⟨trivial, h⟩⟩)).trans (p.rootedCount_root H K)

/-- The connected-set count with a right attachment is affine in the left
rooted count. The multiplier excludes the right root's singleton. -/
theorem connectedSetCount_attach [Finite A] [Finite B] [Finite X] :
    connectedSetCount (p.graph H K) =
      connectedSetCount H + connectedSetsCard K (fun S => p.b ∉ S) +
        rootedCount H p.a * (rootedCount K p.b - 1) := by
  have hH := connectedSetsCard_partition H (fun _ => True) (fun S => p.a ∈ S)
  rw [← connectedSetCount_eq] at hH
  have h₁ : connectedSetsCard H (fun S => True ∧ p.a ∈ S) = rootedCount H p.a :=
    connectedSetsCard_congr (fun _ => by simp)
  have h₂ : connectedSetsCard H (fun S => True ∧ p.a ∉ S) =
      connectedSetsCard H (fun S => p.a ∉ S) := connectedSetsCard_congr (fun _ => by simp)
  rw [h₁, h₂] at hH
  rw [p.connectedSetCount_graph H K, hH, Nat.mul_sub, mul_one]
  have h := Nat.le_mul_of_pos_right (rootedCount H p.a) (rootedCount_pos K p.b)
  omega

theorem connectedSetCount_move_lt [Finite A] [Finite B] [Finite X] [Nontrivial B]
    (hK : K.Connected) {a' : A} (h : rootedCount H a' < rootedCount H p.a) :
    connectedSetCount ((p.move a').graph H K) < connectedSetCount (p.graph H K) := by
  rw [(p.move a').connectedSetCount_attach H K, p.connectedSetCount_attach H K]
  change _ + _ + rootedCount H a' * (rootedCount K p.b - 1) <
    _ + _ + rootedCount H p.a * (rootedCount K p.b - 1)
  have hp := one_lt_rootedCount hK p.b
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h (by omega)) _

end OnePoint
end D5.S3.Combinatorics.Graph.UnicyclicMinimization
