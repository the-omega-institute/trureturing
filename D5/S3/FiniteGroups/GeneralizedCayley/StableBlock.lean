/- GID: D5/S3/FiniteGroups/GeneralizedCayley/StableBlock
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/GeneralizedCayley/StableBlock
   mirror-E: none(waiver:pure-finite-group-theorem)
   anchors: []
   utility: none
   digest: Uniform selections in a block with an involution. -/

import D5.S3.FiniteGroups.GeneralizedCayley.InvolutionSelection

namespace D5.S3.FiniteGroups.GeneralizedCayley.Selection

open Set Function

variable {A : Type*} [Finite A]
variable {n : ℕ} [NeZero n]

abbrev Cell (j : A → A) (row : A → ZMod n) (x y : ZMod n) :=
  {a : A // row a = x ∧ row (j a) = y}

def reverseCell {j : A → A} (hj : Involutive j) (row : A → ZMod n) (x y : ZMod n) :
    Cell j row x y ≃ Cell j row y x where
  toFun a := ⟨j a.1, a.2.2, by rw [hj a.1]; exact a.2.1⟩
  invFun a := ⟨j a.1, a.2.2, by rw [hj a.1]; exact a.2.1⟩
  left_inv a := Subtype.ext (hj a.1)
  right_inv a := Subtype.ext (hj a.1)

variable {Y : Type*} [Finite Y]
variable {j : A → A} (hj : Involutive j) (row : A → ZMod n) {k : Y → Y}
variable (c : ℕ)
variable (labels : ∀ x y, x ≠ y → Cell j row x y ≃ Fin c)
variable (diagonal : ∀ x, Cell j row x x ≃ Y)

noncomputable def pairedLabel (x y : ZMod n) (hxy : x ≠ y) :
    Cell j row x y ≃ Fin c :=
  if x.val < y.val then labels x y hxy
  else (reverseCell hj row x y).trans (labels y x hxy.symm)

omit [Finite A] in
lemma pairedLabel_reverse (x y : ZMod n) (hxy : x ≠ y) (a : Cell j row x y) :
    pairedLabel hj row c labels y x hxy.symm (reverseCell hj row x y a) =
      pairedLabel hj row c labels x y hxy a := by
  have hne : x.val ≠ y.val := fun h => hxy (ZMod.val_injective n h)
  have hi : reverseCell hj row y x (reverseCell hj row x y a) = a := Subtype.ext (hj a.1)
  by_cases hlt : x.val < y.val
  · have hnot : ¬ y.val < x.val := by omega
    simp [pairedLabel, hlt, hnot, hi]
  · have hgt : y.val < x.val := by omega
    simp [pairedLabel, hlt, hgt]

private def offsetOf (x : ZMod n) (y : {y : ZMod n // y ≠ x}) : Offset n :=
  ⟨y.1 - x, sub_ne_zero.mpr y.2⟩

private def endpointOf (x : ZMod n) (o : Offset n) : {y : ZMod n // y ≠ x} :=
  ⟨x + o.1, fun h => o.2 (add_left_cancel (h.trans (add_zero x).symm))⟩

omit [NeZero n] in
private lemma endpoint_offset (x : ZMod n) (y : {y : ZMod n // y ≠ x}) :
    endpointOf x (offsetOf x y) = y :=
  Subtype.ext (by change x + (y.1 - x) = y.1; rw [add_comm, sub_add_cancel])

omit [NeZero n] in
private lemma offset_endpoint (x : ZMod n) (o : Offset n) :
    offsetOf x (endpointOf x o) = o :=
  Subtype.ext (add_sub_cancel_left x o.1)

omit [Finite A] [Finite Y] [NeZero n] in
private lemma diagonal_cmp {x y : ZMod n} (h : x = y)
    (a : Cell j row x x) (b : Cell j row y y) :
    diagonal x a = diagonal y b ↔ a.1 = b.1 := by
  subst y
  exact (diagonal x).injective.eq_iff.trans Subtype.ext_iff

omit [Finite A] [NeZero n] in
private lemma paired_cmp {x y u v : ZMod n} (hx : x = u) (hy : y = v)
    (hxy : x ≠ y) (huv : u ≠ v) (a : Cell j row x y) (b : Cell j row u v) :
    pairedLabel hj row c labels x y hxy a = pairedLabel hj row c labels u v huv b ↔
      a.1 = b.1 := by
  subst u
  subst v
  exact (pairedLabel hj row c labels x y hxy).injective.eq_iff.trans Subtype.ext_iff

noncomputable def slotOf (a : A) : Slot n c Y := by
  classical
  exact if h : row (j a) = row a then
    Sum.inr (diagonal (row a) ⟨a, rfl, h⟩)
  else Sum.inl (offsetOf (row a) ⟨row (j a), h⟩,
    pairedLabel hj row c labels (row a) (row (j a)) (Ne.symm h) ⟨a, rfl, rfl⟩)

omit [Finite A] [Finite Y] in
lemma slotOf_flip
    (hdiag : ∀ x a, diagonal x (reverseCell hj row x x a) = k (diagonal x a)) (a : A) :
    slotOf hj row c labels diagonal (j a) = flipSlot n c k (slotOf hj row c labels diagonal a) := by
  classical
  by_cases h : row (j a) = row a
  · have he : row (j (j a)) = row (j a) := by rw [hj a, h]
    simp only [slotOf, dite_eq_left h, dite_eq_left he, flipSlot, Sum.map_inr, Sum.inr.injEq]
    have he' := hdiag (row a) ⟨a, rfl, h⟩
    rw [← he']
    exact (diagonal_cmp row diagonal h _ _).2 rfl
  · have he : row (j (j a)) ≠ row (j a) := by rw [hj a]; exact Ne.symm h
    simp only [slotOf, dite_eq_right h, dite_eq_right he, flipSlot, Sum.map_inl, Sum.inl.injEq]
    apply Prod.ext
    · apply Subtype.ext
      change row (j (j a)) - row (j a) = -(row (j a) - row a)
      rw [hj a, neg_sub]
    · have he' := pairedLabel_reverse hj row c labels (row a) (row (j a)) (Ne.symm h)
        ⟨a, rfl, rfl⟩
      rw [← he']
      exact (paired_cmp hj row c labels rfl (congrArg row (hj a)) _ _ _ _).2 rfl

noncomputable def rowEquiv (x : ZMod n) : {a : A // row a = x} ≃ Slot n c Y := by
  classical
  refine Equiv.ofBijective (fun a => slotOf hj row c labels diagonal a.1) ⟨?_, ?_⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hr : row a = row b := ha.trans hb.symm
    by_cases hda : row (j a) = row a <;> by_cases hdb : row (j b) = row b
    · simp only [slotOf, dite_eq_left hda, dite_eq_left hdb, Sum.inr.injEq] at hab
      apply Subtype.ext
      exact (diagonal_cmp row diagonal hr _ _).1 hab
    · simp [slotOf, hda, hdb] at hab
    · simp [slotOf, hda, hdb] at hab
    · simp only [slotOf, dite_eq_right hda, dite_eq_right hdb, Sum.inl.injEq, Prod.mk.injEq] at hab
      have hr' : row (j a) = row (j b) := by
        have hh := congrArg Subtype.val hab.1
        change row (j a) - row a = row (j b) - row b at hh
        rw [hr] at hh
        exact sub_left_injective hh
      apply Subtype.ext
      exact (paired_cmp hj row c labels hr hr' _ _ _ _).1 hab.2
  · rintro (⟨o, t⟩ | y)
    · let z := endpointOf x o
      let a := (pairedLabel hj row c labels x z.1 z.2.symm).symm t
      refine ⟨⟨a.1, a.2.1⟩, ?_⟩
      have he : row (j a.1) ≠ row a.1 := fun h => z.2 (a.2.2.symm.trans (h.trans a.2.1))
      simp only [slotOf, dite_eq_right he, Sum.inl.injEq, Prod.mk.injEq]
      refine ⟨Subtype.ext ?_, ?_⟩
      · change row (j a.1) - row a.1 = o.1
        rw [a.2.1, a.2.2]
        exact congrArg Subtype.val (offset_endpoint x o)
      · rw [← (pairedLabel hj row c labels x z.1 z.2.symm).apply_symm_apply t]
        exact (paired_cmp hj row c labels a.2.1 a.2.2 _ _ _ _).2 rfl
    · let a := (diagonal x).symm y
      refine ⟨⟨a.1, a.2.1⟩, ?_⟩
      have he := a.2.2.trans a.2.1.symm
      simp only [slotOf, dite_eq_left he, Sum.inr.injEq]
      rw [← (diagonal x).apply_symm_apply y]
      exact (diagonal_cmp row diagonal a.2.1 _ _).2 rfl

omit [Finite A] in
include labels in
/-- Transfer the cyclic selection to a finite block with equal off-diagonal cells and
equivariantly identified diagonal cells. -/
theorem select_stable_block (hc : 0 < c)
    (hdiag : ∀ x a, diagonal x (reverseCell hj row x x a) = k (diagonal x a))
    (hk : Involutive k) (b : ℕ)
    (hb : b ≤ (n - 1) * c + Nat.card Y)
    (hp : b % 2 = 0 ∨ n % 2 = 0 ∨ ∃ y, k y = y) :
    ∃ S : Set A, Stable j S ∧ ∀ x, (S ∩ {a | row a = x}).ncard = b := by
  obtain ⟨U, hU, hUb⟩ := (stable_slots n c hc hk b).mpr ⟨hb, hp⟩
  let S : Set A := {a | slotOf hj row c labels diagonal a ∈ U}
  refine ⟨S, fun a => ?_, fun x => ?_⟩
  · change slotOf hj row c labels diagonal (j a) ∈ U ↔ _
    rw [slotOf_flip hj row c labels diagonal hdiag a]
    exact hU _
  · let e := rowEquiv hj row c labels diagonal x
    have hc : (S ∩ {a | row a = x}).ncard = U.ncard := by
      apply Set.ncard_congr'
      let f : ↥(S ∩ {a | row a = x}) ≃ {a : {a : A // row a = x} // e a ∈ U} :=
        { toFun := fun a => ⟨⟨a.1, a.2.2⟩, a.2.1⟩
          invFun := fun a => ⟨a.1.1, a.2, a.1.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact f.trans (e.subtypeEquiv (fun _ => Iff.rfl))
    exact hc.trans hUb

end D5.S3.FiniteGroups.GeneralizedCayley.Selection
