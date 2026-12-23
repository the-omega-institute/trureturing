/- GID: D5/S3/FiniteGroups/SubdirectProducts/DoubleDerivedPair
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/SubdirectProducts/DoubleDerivedPair
   mirror-E: none(waiver:pure-group-theory)
   anchors: []
   utility: none
   digest: Supported commutators determine a subdirect product's double derived subgroup. -/

import Mathlib.GroupTheory.Commutator.Basic

/-! The result is for arbitrary groups. Normality and finiteness need not be
assumed: equality with the ambient double derived subgroup already supplies
normality of `B`. Subgroup commutators are taken in the ambient product. -/

set_option autoImplicit false

namespace D5.S3.FiniteGroups.SubdirectProducts.DoubleDerivedPair

open scoped commutatorElement

variable {A C : Type*} [Group A] [Group C]

private theorem supported_left (K : Subgroup (A × C)) (B D : Subgroup A)
    (hb : B.map (MonoidHom.inl A C) ≤ K) (hd : D ≤ K.map (MonoidHom.fst A C)) :
    (⁅B, D⁆).map (MonoidHom.inl A C) ≤ ⁅K, K⁆ := by
  rw [Subgroup.map_le_iff_le_comap]
  apply Subgroup.commutator_le.mpr
  intro b hb' d hd'
  obtain ⟨q, hq, he⟩ := hd hd'
  rcases q with ⟨q1, q2⟩
  have ht := Subgroup.commutator_mem_commutator
    (hb (Subgroup.mem_map_of_mem _ hb')) hq
  change (⁅b, d⁆, 1) ∈ ⁅K, K⁆
  simpa [commutatorElement_def, ← he, Prod.mul_def] using ht

private theorem supported_right (K : Subgroup (C × A)) (B D : Subgroup A)
    (hb : B.map (MonoidHom.inr C A) ≤ K) (hd : D ≤ K.map (MonoidHom.snd C A)) :
    (⁅B, D⁆).map (MonoidHom.inr C A) ≤ ⁅K, K⁆ := by
  rw [Subgroup.map_le_iff_le_comap]
  apply Subgroup.commutator_le.mpr
  intro b hb' d hd'
  obtain ⟨q, hq, he⟩ := hd hd'
  rcases q with ⟨q1, q2⟩
  have ht := Subgroup.commutator_mem_commutator
    (hb (Subgroup.mem_map_of_mem _ hb')) hq
  change (1, ⁅b, d⁆) ∈ ⁅K, K⁆
  simpa [commutatorElement_def, ← he, Prod.mul_def] using ht

/-- For a pair subgroup with onto coordinates, `A'' = B`, and `[B,A'] = B`,
its double derived subgroup equals `B × B` exactly when it contains `B × B`. -/
theorem double_derived_eq_prod (K : Subgroup (A × A)) (B : Subgroup A)
    (hfst : K.map (MonoidHom.fst A A) = ⊤)
    (hsnd : K.map (MonoidHom.snd A A) = ⊤)
    (hdd : ⁅commutator A, commutator A⁆ = B)
    (hB : ⁅B, commutator A⁆ = B) :
    ⁅⁅K, K⁆, ⁅K, K⁆⁆ = B.prod B ↔ B.prod B ≤ K := by
  constructor
  · intro he
    rw [← he]
    exact (Subgroup.commutator_le_self ⁅K, K⁆).trans (Subgroup.commutator_le_self K)
  · intro hprod
    have hBtop : B ≤ ⁅B, (⊤ : Subgroup A)⁆ := by
      calc
        B = ⁅B, commutator A⁆ := hB.symm
        _ ≤ ⁅B, (⊤ : Subgroup A)⁆ := Subgroup.commutator_mono le_rfl le_top
    have hleft := (Subgroup.prod_le_iff.mp hprod).1
    have hright := (Subgroup.prod_le_iff.mp hprod).2
    have hleft' : B.map (MonoidHom.inl A A) ≤ ⁅K, K⁆ :=
      (Subgroup.map_mono hBtop).trans (supported_left K B ⊤ hleft (by rw [hfst]))
    have hright' : B.map (MonoidHom.inr A A) ≤ ⁅K, K⁆ :=
      (Subgroup.map_mono hBtop).trans (supported_right K B ⊤ hright (by rw [hsnd]))
    have hf' : (⁅K, K⁆).map (MonoidHom.fst A A) = commutator A := by
      rw [Subgroup.map_commutator, hfst]
      rfl
    have hs' : (⁅K, K⁆).map (MonoidHom.snd A A) = commutator A := by
      rw [Subgroup.map_commutator, hsnd]
      rfl
    apply le_antisymm
    · rw [Subgroup.le_prod_iff]
      constructor
      · rw [Subgroup.map_commutator, hf', hdd]
      · rw [Subgroup.map_commutator, hs', hdd]
    · apply Subgroup.prod_le_iff.mpr
      constructor
      · simpa only [hB] using
          supported_left ⁅K, K⁆ B (commutator A) hleft' (by rw [hf'])
      · simpa only [hB] using
          supported_right ⁅K, K⁆ B (commutator A) hright' (by rw [hs'])

end D5.S3.FiniteGroups.SubdirectProducts.DoubleDerivedPair
