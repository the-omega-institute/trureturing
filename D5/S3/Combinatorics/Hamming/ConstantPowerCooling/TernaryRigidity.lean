/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TernaryRigidity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/TernaryRigidity
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Uniform ternary differences on balanced Fano triples force equal rows. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.SlopeBalance

/-! Exterior incidence from Research 23, comment 7904265815. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

open Finset

namespace AffineCover

abbrev Word := Fin 7 → Fin 3
abbrev Rows := Fin 7 → Word

def delta (u v : Word) := univ.filter fun i => u i ≠ v i

def weight (x a : Fin 7) : ℕ :=
  if CyclicExterior.shift (a - x) = 0 then 1 else 2

def rigidData (R : Rows) : Prop :=
  ∀ x y, R x ≠ R y →
    (delta (R x) (R y)).card = 3 ∧
    (∑ a ∈ delta (R x) (R y), weight x a * weight y a) = 7 ∧
    ∀ i ∈ delta (R x) (R y), ∀ j ∈ delta (R x) (R y),
      R x i - R y i = R x j - R y j

private theorem entry {u v : Word} {i : Fin 7} : i ∈ delta u v ↔ u i ≠ v i := by
  simp [delta]

private theorem exclusive {S T : Finset (Fin 7)} (e : S.card = T.card) (h : S ≠ T) :
    ∃ i ∈ S, i ∉ T := by
  by_contra! k
  exact h (eq_of_subset_of_card_le k e.ge)

private theorem common {R : Rows} (h : rigidData R) (x y z : Fin 7)
    (xy : R x ≠ R y) (xz : R x ≠ R z) :
    delta (R x) (R y) = delta (R x) (R z) := by
  by_contra ne
  have yz : R y ≠ R z := fun e => ne (by rw [e])
  obtain ⟨a,_,u⟩ := h x y xy
  obtain ⟨b,_,v⟩ := h x z xz
  obtain ⟨c,_,w⟩ := h y z yz
  obtain ⟨i,hi,ni⟩ := exclusive (a.trans b.symm) ne
  obtain ⟨j,hj,nj⟩ := exclusive (b.trans a.symm) (Ne.symm ne)
  have ei : R x i = R z i := Classical.byContradiction fun d => ni (entry.mpr d)
  have ej : R x j = R y j := Classical.byContradiction fun d => nj (entry.mpr d)
  have ii : i ∈ delta (R y) (R z) :=
    entry.mpr fun e => entry.mp hi (ei.trans e.symm)
  have jj : j ∈ delta (R y) (R z) :=
    entry.mpr fun e => entry.mp hj (ej.trans e)
  have q := w i ii j jj
  rw [← ei,← ej] at q
  have different : R x i - R y i ≠ R x j - R z j := by
    rw [← q]
    exact (by decide : ∀ p r : Fin 3, p ≠ r → p - r ≠ r - p) _ _ (entry.mp hi)
  have sub : delta (R x) (R y) ⊆ delta (R y) (R z) := by
    intro k hk
    apply entry.mpr
    intro e
    have m : k ∈ delta (R x) (R z) := entry.mpr (by rw [← e]; exact entry.mp hk)
    exact different ((u i hi k hk).trans (by rw [e]; exact v k m j hj))
  exact nj ((eq_of_subset_of_card_le sub (by omega)).symm ▸ jj)

set_option maxHeartbeats 3000000 in
private theorem obstruction (S : Finset (Fin 7)) (hs : S.card = 3) :
    ∃ z, ∀ x, (∑ a ∈ S, weight x a * weight z a) ≠ 7 := by
  have test : ∀ a b c : Fin 7, a ≠ b → a ≠ c → b ≠ c →
      ∃ z, ∀ x, (∑ i ∈ ({a,b,c} : Finset (Fin 7)), weight x i * weight z i) ≠ 7 := by
    decide +kernel
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp hs
  exact test a b c ab ac bc

theorem ternary_rigidity (R : Rows) (x : Fin 7) (v : Word)
    (h : rigidData R) (hv : R x = v) : ∀ y, R y = v := by
  subst v
  intro y
  by_contra yx
  obtain ⟨z,hz⟩ := obstruction _ (h x y (Ne.symm yx)).1
  by_cases xz : R x = R z
  · have e := (h y z (by rw [← xz]; exact yx)).2.1
    have d : delta (R y) (R z) = delta (R x) (R y) := by
      ext i
      rw [entry,entry,← xz,ne_comm]
    rw [d] at e
    exact hz y e
  · rw [common h x y z (Ne.symm yx) xz] at hz
    exact hz x (h x z xz).2.1

end AffineCover
end CPECCBridge.Biplane
