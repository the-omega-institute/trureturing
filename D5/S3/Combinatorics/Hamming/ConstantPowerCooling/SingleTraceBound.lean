/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SingleTraceBound
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/SingleTraceBound
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Maximum-degree counting excludes both three-center trace profiles. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CliquePacking

/-! Single-center traces and a maximum-degree witness bound. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

open Finset

variable {V : Type*} [DecidableEq V]

private theorem trace_cover_bound (S : Finset (Finset V)) (W : Finset V) (d : ℕ)
    (cap : ∀ B ∈ S, (B ∩ W).card ≤ d)
    (cover : ∀ x ∈ W, ∃ B ∈ S, x ∈ B) : W.card ≤ S.card * d := by
  have sub : W ⊆ S.biUnion (fun B => B ∩ W) := by
    intro x hx
    obtain ⟨B, hb, xb⟩ := cover x hx
    exact mem_biUnion.mpr ⟨B, hb, mem_inter.mpr ⟨xb, hx⟩⟩
  calc
    W.card ≤ _ := card_le_card sub
    _ ≤ ∑ B ∈ S, (B ∩ W).card := card_biUnion_le
    _ ≤ ∑ _B ∈ S, d := sum_le_sum cap
    _ = _ := by simp

theorem three_center_obstruction (S : Finset (Finset V)) (W : Finset V)
    (size : ∀ A ∈ S, A.card = 10)
    (linear : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (B ∩ A).card ≤ 1)
    (twice : ∀ z ∈ W, ∃ B ∈ S, ∃ C ∈ S, B ≠ C ∧ z ∈ B ∧ z ∈ C ∧
      ∀ D ∈ S, z ∈ D → D = B ∨ D = C)
    (forbidden : ∀ A ∈ S, ∀ z ∈ W, z ∉ A → ∃ F ⊆ A, F.card = 9 ∧
      ∀ B ∈ S, z ∈ B → Disjoint B F)
    (profile : S.card = 15 ∧ 58 ≤ W.card ∨ S.card = 13 ∧ 44 ≤ W.card) : False := by
  obtain ⟨A, ha, best⟩ := exists_max_image S (fun B => (B ∩ W).card)
    (card_pos.mp (by omega))
  let H := S.filter fun B => B ≠ A ∧ (B ∩ (A ∩ W)).Nonempty
  have hs : H ⊆ S := filter_subset _ _
  have many : (A ∩ W).card ≤ H.card * 1 := by
    apply trace_cover_bound
    · intro B hb
      have sub : B ∩ (A ∩ W) ⊆ B ∩ A := fun x hx =>
        mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_inter.mp (mem_inter.mp hx).2).1⟩
      exact (card_le_card sub).trans (linear A ha B (hs hb) (mem_filter.mp hb).2.1.symm)
    intro z hz
    obtain ⟨za, zw⟩ := mem_inter.mp hz
    obtain ⟨B, hb, C, hc, bc, zb, zc, _⟩ := twice z zw
    by_cases e : B = A
    · exact ⟨C, mem_filter.mpr ⟨hc, fun h => bc (e.trans h.symm),
        z, mem_inter.mpr ⟨zc, hz⟩⟩, zc⟩
    exact ⟨B, mem_filter.mpr ⟨hb, e, z, mem_inter.mpr ⟨zb, hz⟩⟩, zb⟩
  have bound : W.card ≤ (S \ H).card * (A ∩ W).card := by
    apply trace_cover_bound
    · exact fun B hb => best B (mem_sdiff.mp hb).1
    intro z zw
    obtain ⟨B, hb, C, hc, bc, zb, zc, only⟩ := twice z zw
    by_cases bh : B ∈ H
    · by_cases ch : C ∈ H
      · obtain ⟨ba, x, hx⟩ := (mem_filter.mp bh).2
        obtain ⟨ca, y, hy⟩ := (mem_filter.mp ch).2
        have za : z ∉ A := fun h => (only A ha h).elim ba.symm ca.symm
        obtain ⟨F, sub, nf, avoid⟩ := forbidden A ha z zw za
        obtain ⟨xb, xw⟩ := mem_inter.mp hx
        obtain ⟨yc, yw⟩ := mem_inter.mp hy
        have xa := (mem_inter.mp xw).1
        have ya := (mem_inter.mp yw).1
        have xf : x ∈ A \ F := mem_sdiff.mpr ⟨xa, disjoint_left.mp (avoid B hb zb) xb⟩
        have yf : y ∈ A \ F := mem_sdiff.mpr ⟨ya, disjoint_left.mp (avoid C hc zc) yc⟩
        have small : (A \ F).card ≤ 1 := by rw [card_sdiff_of_subset sub, size A ha, nf]
        have xy := card_le_one.mp small x xf y yf
        subst y
        have zx := card_le_one.mp (linear B hb C hc bc)
          z (mem_inter.mpr ⟨zc, zb⟩) x (mem_inter.mpr ⟨yc, xb⟩)
        exact False.elim (za (zx.symm ▸ xa))
      exact ⟨C, mem_sdiff.mpr ⟨hc, ch⟩, zc⟩
    exact ⟨B, mem_sdiff.mpr ⟨hb, bh⟩, zb⟩
  rw [card_sdiff_of_subset hs] at bound
  rw [Nat.mul_one] at many
  have nh := card_le_card hs
  have total : (S.card - H.card) + (A ∩ W).card ≤ S.card := by omega
  have sq := Nat.pow_le_pow_left total 2
  have amgm : 4 * ((S.card - H.card) * (A ∩ W).card) ≤ S.card * S.card := by
    simpa only [pow_two, mul_assoc] using
      (four_mul_le_sq_add (S.card - H.card) (A ∩ W).card).trans sq
  have finalBound := (Nat.mul_le_mul_left 4 bound).trans amgm
  rcases profile with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at finalBound <;> omega

end CPECCBridge
