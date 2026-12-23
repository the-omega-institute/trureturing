/- GID: D5/S3/FiniteGroups/GeneralizedCayley/PairedBlock
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/GeneralizedCayley/PairedBlock
   mirror-E: none(waiver:pure-finite-group-theorem)
   anchors: []
   utility: none
   digest: Uniform selections in paired complete bipartite blocks. -/

import D5.S3.FiniteGroups.GeneralizedCayley.StableBlock

namespace D5.S3.FiniteGroups.GeneralizedCayley.Selection

open Set Function

variable {A : Type*}
variable {n : ℕ} [NeZero n]

/-- Cyclic differences label a complete bipartite block with constant multiplicity. -/
theorem select_paired_block (left right : A → ZMod n) (c b : ℕ)
    (labels : ∀ x y, {a : A // left a = x ∧ right a = y} ≃ Fin c)
    (hb : b ≤ n * c) :
    ∃ S : Set A, (∀ x, (S ∩ {a | left a = x}).ncard = b) ∧
      (∀ y, (S ∩ {a | right a = y}).ncard = b) := by
  classical
  have hsize : (univ : Set (ZMod n × Fin c)).ncard = n * c := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, Fintype.card_fin]
  obtain ⟨U, _, hU⟩ := Set.exists_subset_card_eq (hsize.symm ▸ hb)
  let slot (a : A) : ZMod n × Fin c :=
    (right a - left a, labels (left a) (right a) ⟨a, rfl, rfl⟩)
  let S : Set A := slot ⁻¹' U
  have cmp {x y x' y' : ZMod n} (hx : x = x') (hy : y = y')
      (a : {a : A // left a = x ∧ right a = y})
      (a' : {a : A // left a = x' ∧ right a = y'}) :
      labels x y a = labels x' y' a' ↔ a.1 = a'.1 := by
    subst x'; subst y'
    exact (labels x y).injective.eq_iff.trans Subtype.ext_iff
  have transport (f : A → ZMod n) (x : ZMod n)
      (hi : ∀ a a', f a = x → f a' = x → slot a = slot a' → a = a')
      (hs : ∀ p, ∃ a, f a = x ∧ slot a = p) :
      (S ∩ {a | f a = x}).ncard = b := by
    have hbij : Set.BijOn slot (S ∩ {a | f a = x}) U := by
      refine ⟨fun _ h => h.1, fun _ ha _ ha' he => hi _ _ ha.2 ha'.2 he, ?_⟩
      intro p hp
      obtain ⟨a, ha, hpa⟩ := hs p
      refine ⟨a, ⟨?_, ha⟩, hpa⟩
      change slot a ∈ U
      rwa [hpa]
    exact hbij.ncard_eq.trans hU
  refine ⟨S, fun x => transport left x ?_ ?_, fun y => transport right y ?_ ?_⟩
  · intro a a' ha ha' he
    have hL : left a = left a' := ha.trans ha'.symm
    have hR : right a = right a' := by
      have h := congrArg Prod.fst he
      change right a - left a = right a' - left a' at h
      rw [hL] at h
      exact sub_left_injective h
    exact (cmp hL hR _ _).1 (congrArg Prod.snd he)
  · rintro ⟨d, t⟩
    let a := (labels x (d + x)).symm t
    refine ⟨a.1, a.2.1, Prod.ext ?_ ?_⟩
    · change right a.1 - left a.1 = d
      rw [a.2.1, a.2.2, add_sub_cancel_right]
    · change labels (left a.1) (right a.1) ⟨a.1, rfl, rfl⟩ = t
      rw [← (labels x (d + x)).apply_symm_apply t]
      exact (cmp a.2.1 a.2.2 _ _).2 rfl
  · intro a a' ha ha' he
    have hR : right a = right a' := ha.trans ha'.symm
    have hL : left a = left a' := by
      have h := congrArg Prod.fst he
      change right a - left a = right a' - left a' at h
      rw [hR] at h
      exact sub_right_injective h
    exact (cmp hL hR _ _).1 (congrArg Prod.snd he)
  · rintro ⟨d, t⟩
    let a := (labels (y - d) y).symm t
    refine ⟨a.1, a.2.2, Prod.ext ?_ ?_⟩
    · change right a.1 - left a.1 = d
      rw [a.2.1, a.2.2, sub_sub_cancel]
    · change labels (left a.1) (right a.1) ⟨a.1, rfl, rfl⟩ = t
      rw [← (labels (y - d) y).apply_symm_apply t]
      exact (cmp a.2.1 a.2.2 _ _).2 rfl

end D5.S3.FiniteGroups.GeneralizedCayley.Selection
