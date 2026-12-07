/- GID: D5/S3/FiniteGroups/CosetActions/AdditiveCosetFiberRigidity
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/CosetActions/AdditiveCosetFiberRigidity
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Numerical multiplier rigidity for labelled cosets in finite abelian groups. -/

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

/-!
The labelled coset construction underlying Theorem 11 of arXiv:2612.07668v1.
The ambient additive group is arbitrary and finite. The representatives need
not be linear, and the distinct subgroup directions need not have equal sizes.
-/

set_option autoImplicit false

namespace D5.S3.FiniteGroups.CosetActions.AdditiveCosetFiberRigidity

variable {V : Type*} [AddCommGroup V] [Fintype V]

/-- Reduction along the concrete divisibility `M ∣ h * M`. -/
def reduction (h M : ℕ) : ZMod (h * M) →+* ZMod M :=
  ZMod.castHom (dvd_mul_left M h) (ZMod M)

/-- The finite union of the cosets at their prescribed cyclic labels. -/
noncomputable def labelledCosets (h M : ℕ) (S : Finset (ZMod (h * M)))
    (H : Fin (h - 1) → AddSubgroup V) (a : ZMod (h * M) → Fin (h - 1) → V) :
    Finset (V × ZMod (h * M)) := by
  classical
  exact S.biUnion fun x => Finset.univ.biUnion fun j =>
    (Finset.univ.filter fun v => v ∈ H j).image fun v =>
      (a x j + v, x + (((j.val + 1) * M : ℕ) : ZMod (h * M)))

private theorem mem_labelledCosets (h M : ℕ) (S : Finset (ZMod (h * M)))
    (H : Fin (h - 1) → AddSubgroup V) (a : ZMod (h * M) → Fin (h - 1) → V)
    (u : V) (y : ZMod (h * M)) :
    (u, y) ∈ labelledCosets h M S H a ↔
      ∃ x ∈ S, ∃ j, y = x + (((j.val + 1) * M : ℕ) : ZMod (h * M)) ∧
        u - a x j ∈ H j := by
  classical
  simp only [labelledCosets, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨x, hx, j, v, hv, hu, hy⟩
    exact ⟨x, hx, j, hy.symm, by simpa [← hu] using hv⟩
  · rintro ⟨x, hx, j, hy, hu⟩
    exact ⟨x, hx, j, u - a x j, hu, by abel, hy.symm⟩

private theorem scalar_inverse (s : ℤ)
    (hs : Nat.Coprime s.natAbs (Fintype.card V)) :
    ∃ t : ℤ, ∀ v : V, t • (s • v) = v := by
  have hg : Int.gcd s (Fintype.card V) = 1 := by
    simpa [Int.gcd_def] using hs.gcd_eq_one
  refine ⟨Int.gcdA s (Fintype.card V), fun v => ?_⟩
  have he := congrArg (fun k : ℤ => k • v) (Int.gcd_eq_gcd_ab s (Fintype.card V))
  rw [hg, Nat.cast_one, one_smul, add_smul, mul_smul, mul_comm (Fintype.card V : ℤ), mul_smul,
    natCast_zsmul, card_nsmul_eq_zero, smul_zero, add_zero] at he
  simpa [smul_smul, mul_comm] using he.symm

private def label (h M : ℕ) (x : ZMod (h * M)) (j : Fin (h - 1)) : ZMod (h * M) :=
  x + (((j.val + 1) * M : ℕ) : ZMod (h * M))

private theorem reduction_label (h M : ℕ) (x : ZMod (h * M)) (j : Fin (h - 1)) :
    reduction h M (label h M x j) = reduction h M x := by
  simp [label, reduction, Nat.cast_mul, ZMod.natCast_self]

private theorem label_unique {h M : ℕ} (hh : 1 ≤ h) (hm : 0 < M)
    (S : Finset (ZMod (h * M)))
    (hS : Set.InjOn (reduction h M) (S : Set (ZMod (h * M))))
    {x x' : ZMod (h * M)} (hx : x ∈ S) (hx' : x' ∈ S)
    {j j' : Fin (h - 1)} (he : label h M x j = label h M x' j') :
    x = x' ∧ j = j' := by
  have hxx : x = x' := hS hx hx' (by
    simpa only [reduction_label] using congrArg (reduction h M) he)
  refine ⟨hxx, ?_⟩
  subst x'
  have hc : (((j.val + 1) * M : ℕ) : ZMod (h * M)) =
      (((j'.val + 1) * M : ℕ) : ZMod (h * M)) := add_left_cancel he
  have hj : j.val + 1 < h := by omega
  have hj' : j'.val + 1 < h := by omega
  have ht := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hc
  rw [Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right hj hm),
    Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right hj' hm)] at ht
  have hn := Nat.eq_of_mul_eq_mul_right hm ht
  apply Fin.ext
  omega

private theorem fibre_at_label {h M : ℕ} (hh : 1 ≤ h) (hm : 0 < M)
    (S : Finset (ZMod (h * M)))
    (hS : Set.InjOn (reduction h M) (S : Set (ZMod (h * M))))
    (H : Fin (h - 1) → AddSubgroup V) (a : ZMod (h * M) → Fin (h - 1) → V)
    {x : ZMod (h * M)} (hx : x ∈ S) (j : Fin (h - 1)) (u : V) :
    (u, label h M x j) ∈ labelledCosets h M S H a ↔ u - a x j ∈ H j := by
  rw [mem_labelledCosets]
  constructor
  · rintro ⟨x', hx', j', he, hu⟩
    obtain ⟨rfl, rfl⟩ := label_unique hh hm S hS hx hx' he
    exact hu
  · intro hu
    exact ⟨x, hx, j, rfl, hu⟩

end D5.S3.FiniteGroups.CosetActions.AdditiveCosetFiberRigidity
