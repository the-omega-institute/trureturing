/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ResidualBlock
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/ResidualBlock
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Two exterior pencils leave a unique block containing every residual miss. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CliquePacking

/-! The two exterior pencils in the nine-light configuration. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

variable {V I : Type*} [DecidableEq V]

theorem unique_residual_block (D : Finset I) (W : I → Finset V) (nd : D.card = 16)
    (hl : ∀ ⦃i j : I⦄, i ∈ D → j ∈ D → i ≠ j → (W i ∩ W j).card ≤ 1)
    (u v : V) (uv : u ≠ v) (shared : ∃ i ∈ D, u ∈ W i ∧ v ∈ W i)
    (a b : ℕ) (ha : (D.filter fun i => u ∈ W i).card + a = 10)
    (hb : (D.filter fun i => v ∈ W i).card + b = 10) (cost : 4 ≤ a + b)
    (R : Finset V) (nr : 2 ≤ R.card)
    (meet : ∀ i ∈ D, u ∉ W i → v ∉ W i → R ⊆ W i) :
    a + b = 4 ∧ ∃ f ∈ D, u ∉ W f ∧ v ∉ W f ∧ R ⊆ W f ∧
      ∀ i ∈ D, u ∉ W i → v ∉ W i → i = f := by
  classical
  let P := D.filter fun i => u ∈ W i
  let Q := D.filter fun i => v ∈ W i
  let F := D \ (P ∪ Q)
  have sub : P ∪ Q ⊆ D := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have both : (P ∩ Q).card = 1 := by
    obtain ⟨i, hi, hu, hv⟩ := shared
    have pos := Finset.card_pos.mpr (show (P ∩ Q).Nonempty from
      ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hi, hu⟩, Finset.mem_filter.mpr ⟨hi, hv⟩⟩⟩)
    have le : (P ∩ Q).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro j hj k hk
      obtain ⟨jp, jq⟩ := Finset.mem_inter.mp hj
      obtain ⟨kp, kq⟩ := Finset.mem_inter.mp hk
      obtain ⟨jd, ju⟩ := Finset.mem_filter.mp jp
      obtain ⟨kd, ku⟩ := Finset.mem_filter.mp kp
      by_contra ne
      exact (not_lt_of_ge (hl jd kd ne)) (Finset.one_lt_card.mpr
        ⟨u, Finset.mem_inter.mpr ⟨ju, ku⟩, v, Finset.mem_inter.mpr
          ⟨(Finset.mem_filter.mp jq).2, (Finset.mem_filter.mp kq).2⟩, uv⟩)
    omega
  have mem (i : I) : i ∈ F ↔ i ∈ D ∧ u ∉ W i ∧ v ∉ W i := by
    by_cases h : i ∈ D <;> simp [F, P, Q, h]
  have le : F.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨id', iu, iv⟩ := (mem i).mp hi
    obtain ⟨jd, ju, jv⟩ := (mem j).mp hj
    by_contra ne
    have s : R ⊆ W i ∩ W j := Finset.subset_inter (meet i id' iu iv) (meet j jd ju jv)
    have := (Finset.card_le_card s).trans (hl id' jd ne)
    omega
  have eq : F.card = D.card - (P ∪ Q).card := Finset.card_sdiff_of_subset sub
  have cnt := Finset.card_union_add_card_inter P Q
  change P.card + a = 10 at ha
  change Q.card + b = 10 at hb
  obtain ⟨f, hf⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
  obtain ⟨fd, fu, fv⟩ := (mem f).mp hf
  exact ⟨by omega, f, fd, fu, fv, meet f fd fu fv, fun i di ui vi =>
    Finset.card_le_one.mp le i ((mem i).mpr ⟨di, ui, vi⟩) f hf⟩

end CPECCBridge
