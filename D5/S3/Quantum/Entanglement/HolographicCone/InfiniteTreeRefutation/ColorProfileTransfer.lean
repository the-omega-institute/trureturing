/- GID: D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/ColorProfileTransfer
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/ColorProfileTransfer
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: From profiles to entropy vectors -/

module

import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.AllNExtremality

/-! From profiles to entropy vectors -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine.maxLineLength 140
set_option linter.privateModule false

namespace D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation
open D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation

@[simp] theorem colorJoin_nonempty {m n : ℕ} (A : Finset (Fin m)) (B : Finset (Fin n)) :
    (colorJoin A B).Nonempty ↔ A.Nonempty ∨ B.Nonempty := by simp [colorJoin]

@[simp] theorem colorJoin_eq_univ {m n : ℕ} (A : Finset (Fin m)) (B : Finset (Fin n)) :
    colorJoin A B = Finset.univ ↔ A = Finset.univ ∧ B = Finset.univ := by
  constructor
  · intro h
    constructor
    · ext p; have hm : Fin.castAdd n p ∈ colorJoin A B := by rw [h]; simp
      simpa using hm
    · ext p; have hm : Fin.natAdd m p ∈ colorJoin A B := by rw [h]; simp
      simpa using hm
  · rintro ⟨rfl,rfl⟩; simp

@[simp] theorem oldCoalition_nonempty (N : ℕ) (A : Finset (Fin N)) (b : Bool) :
    (oldCoalition N A b).Nonempty ↔ A.Nonempty ∨ b = true := by
  cases b <;> simp [oldCoalition]

@[simp] theorem oldCoalition_eq_univ (N : ℕ) (A : Finset (Fin N)) (b : Bool) :
    oldCoalition N A b = Finset.univ ↔ A = Finset.univ ∧ b = true := by
  cases b <;> simp [oldCoalition]

theorem coarseProfile_positive {N : ℕ} {S : Finset (Fin (N + 1)) → ℝ}
    (h : IsNowhereZero N S) : CoarsePositive (coarseProfile S) := by
  intro A b hn hp
  apply h (oldCoalition N A b) ((oldCoalition_nonempty N A b).mpr hn)
  intro he
  obtain ⟨ha,hb⟩ := (oldCoalition_eq_univ N A b).mp he
  rcases hp with hp | hp
  · exact hp ha
  · simp_all

theorem tripleRigid_fullRigid {N : ℕ} {S : Finset (Fin (N + 3)) → ℝ}
    (h : TripleRigid (splitProfile S)) : FullRigid S := by
  intro f g hf hg he
  obtain ⟨c,hc,d,hd,hf',hg'⟩ := h (splitProfile f) (splitProfile g)
    (splitProfile_sac hf) (splitProfile_sac hg) (fun A B => he (newCoalition N A B))
  refine ⟨c,hc,d,hd,?_,?_⟩
  · intro X; obtain ⟨A,B,rfl⟩ := colorJoin_surjective (m := N) (n := 3) X; exact hf' A B
  · intro X; obtain ⟨A,B,rfl⟩ := colorJoin_surjective (m := N) (n := 3) X; exact hg' A B

theorem triplePositive_nowhereZero {N : ℕ} {S : Finset (Fin (N + 3)) → ℝ}
    (h : TriplePositive (splitProfile S)) : IsNowhereZero (N+2) S := by
  intro X hn hp
  obtain ⟨A,B,rfl⟩ := colorJoin_surjective (m := N) (n := 3) X
  apply h A B ((colorJoin_nonempty A B).mp hn)
  by_contra he
  have hh : A = Finset.univ ∧ B = Finset.univ := by simpa using he
  exact hp ((colorJoin_eq_univ A B).mpr hh)

end D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation
