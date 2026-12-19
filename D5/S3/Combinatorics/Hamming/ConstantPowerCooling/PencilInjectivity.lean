/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilInjectivity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/PencilInjectivity
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Two matched pencils exclude repeated full witnesses among eleven misses. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.PencilMatching

/-! Local injectivity for the two-center obstruction. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

variable {V : Type*} [DecidableEq V]

theorem two_center_obstruction (B : Finset (Finset V)) (F M E Y : Finset V)
    (t : V) (c : V → V) (P Q : V → Finset (Finset V))
    (linear : ∀ A ∈ B, ∀ D ∈ B, ∀ x ∈ A, ∀ z ∈ A, x ≠ z → x ∈ D → z ∈ D → A = D)
    (base : F ∈ B) (nm : M.card = 11) (ne : E.card ≤ 8) (nf : (M ∩ F).card ≤ 1)
    (diag : Y ⊆ F) (ny : 1 < Y.card)
    (left : ∀ y ∈ Y, ∀ A ∈ P y, A ∈ B ∧ y ∈ A)
    (right : ∀ y ∈ Y, ∀ D ∈ Q y, D ∈ B ∧ c y ∈ D)
    (diff : ∀ y ∈ Y, c y ≠ t)
    (cover : ∀ y ∈ Y, ∀ x ∈ M \ (E ∪ F), ∃ A ∈ P y, x ∈ A)
    (partner : ∀ y ∈ Y, ∀ A ∈ P y, ∃ D ∈ Q y, Disjoint A D)
    (unique : ∀ y ∈ Y, ∀ D ∈ Q y, ∃! A, A ∈ P y ∧ Disjoint D A)
    (forced : ∀ y ∈ Y, ∀ x ∈ M \ (E ∪ F), ∀ A ∈ P y, x ∈ A →
      ∀ D ∈ Q y, Disjoint A D → t ∈ D) : False := by
  have small : (M ∩ (E ∪ F)).card ≤ 9 := by
    have sub : M ∩ (E ∪ F) ⊆ E ∪ (M ∩ F) := by
      intro x hx
      obtain ⟨xm, xe⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_union.mpr ((Finset.mem_union.mp xe).imp_right fun xf =>
        Finset.mem_inter.mpr ⟨xm, xf⟩)
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (by omega))
  have large : 1 < (M \ (E ∪ F)).card := by
    have := Finset.card_sdiff_add_card_inter M (E ∪ F)
    omega
  obtain ⟨x, hx, z, hz, xz⟩ := Finset.one_lt_card.mp large
  have joint (y : V) (hy : y ∈ Y) : ∃ A ∈ B, y ∈ A ∧ x ∈ A ∧ z ∈ A := by
    obtain ⟨A, ha, xa⟩ := cover y hy x hx
    obtain ⟨D, hd, zd⟩ := cover y hy z hz
    obtain ⟨U, hu, au⟩ := partner y hy A ha
    obtain ⟨W, hw, dw⟩ := partner y hy D hd
    obtain ⟨ub, cu⟩ := right y hy U hu
    obtain ⟨wb, cw⟩ := right y hy W hw
    have eq := linear U ub W wb (c y) cu t (forced y hy x hx A ha xa U hu au)
      (diff y hy) cw (forced y hy z hz D hd zd W hw dw)
    subst W
    have same := (unique y hy U hu).unique ⟨ha, au.symm⟩ ⟨hd, dw.symm⟩
    subst D
    exact ⟨A, (left y hy A ha).1, (left y hy A ha).2, xa, zd⟩
  obtain ⟨y, hy, w, hw, yw⟩ := Finset.one_lt_card.mp ny
  obtain ⟨A, ha, ya, xa, za⟩ := joint y hy
  obtain ⟨D, hd, wd, xd, zd⟩ := joint w hw
  have eq := linear A ha D hd x xa z za xz xd zd
  subst D
  have af := linear A ha F base y ya w wd yw (diag hy) (diag hw)
  exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union.mpr (Or.inr (af ▸ xa)))

end CPECCBridge
