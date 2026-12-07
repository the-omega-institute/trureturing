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

private theorem affine_mem {W : Type*} [AddCommGroup W]
    (D : Finset (V × W)) (s : ℤ) (w : V) (z : W)
    (hinj : Function.Injective (fun p : V × W => s • p))
    (he : D.image (fun p => s • p) = D.image (fun p => p + (w, z)))
    (u : V) (y : W) :
    (s • u - w, s • y - z) ∈ D ↔ (u, y) ∈ D := by
  classical
  constructor
  · intro hu
    have hp : (s • (u, y)) ∈ D.image (fun p => p + (w, z)) := by
      apply Finset.mem_image.mpr
      exact ⟨(s • u - w, s • y - z), hu, by ext <;> simp⟩
    rw [← he] at hp
    obtain ⟨p, hp, hep⟩ := Finset.mem_image.mp hp
    exact hinj hep ▸ hp
  · intro hu
    have hp : s • (u, y) ∈ D.image (fun p => s • p) := Finset.mem_image.mpr ⟨_, hu, rfl⟩
    rw [he] at hp
    obtain ⟨⟨v, q⟩, hp, hep⟩ := Finset.mem_image.mp hp
    have hv : v = s • u - w := eq_sub_of_add_eq (congrArg Prod.fst hep)
    have hq : q = s • y - z := eq_sub_of_add_eq (congrArg Prod.snd hep)
    simpa only [hv, hq] using hp

private theorem recover_direction (H K : AddSubgroup V) (b c : V) (s t : ℤ)
    (ht : ∀ v : V, t • (s • v) = v)
    (hf : ∀ u : V, u - b ∈ H ↔ s • u - c ∈ K) : H = K := by
  have hs (v : V) : s • (t • v) = v := by
    simpa only [smul_smul, mul_comm s t] using ht v
  apply le_antisymm
  · intro v hv
    have hb := (hf b).mp (by simp)
    have hbv := (hf (b + v)).mp (by simpa using hv)
    have hd : s • v ∈ K := by
      have hd := K.sub_mem hbv hb
      simpa only [smul_add, add_sub_sub_cancel, add_sub_cancel_left] using hd
    simpa only [ht] using K.zsmul_mem hd t
  · intro v hv
    have hb := (hf (t • c)).mpr (by simpa only [hs, sub_self] using K.zero_mem)
    have hbv := (hf (t • (c + v))).mpr (by simpa only [hs, add_sub_cancel_left] using hv)
    have hd : t • v ∈ H := by
      have hd := H.sub_mem hbv hb
      simpa only [smul_add, add_sub_sub_cancel, add_sub_cancel_left] using hd
    simpa only [hs] using H.zsmul_mem hd s

private theorem recover_label {h M : ℕ} (hh : 1 ≤ h) (hm : 0 < M)
    (S : Finset (ZMod (h * M)))
    (hS : Set.InjOn (reduction h M) (S : Set (ZMod (h * M))))
    (H : Fin (h - 1) → AddSubgroup V) (hH : Function.Injective H)
    (a : ZMod (h * M) → Fin (h - 1) → V) (s : ℤ) (w : V) (z : ZMod (h * M))
    (ht : ∃ t : ℤ, ∀ v : V, t • (s • v) = v)
    (hinj : Function.Injective (fun p : V × ZMod (h * M) => s • p))
    (he : (labelledCosets h M S H a).image (fun p => s • p) =
      (labelledCosets h M S H a).image (fun p => p + (w, z)))
    {x : ZMod (h * M)} (hx : x ∈ S) (j : Fin (h - 1)) :
    ∃ x' ∈ S, s • label h M x j - z = label h M x' j := by
  have hf := affine_mem (labelledCosets h M S H a) s w z hinj he
  have ha : (a x j, label h M x j) ∈ labelledCosets h M S H a :=
    (fibre_at_label hh hm S hS H a hx j _).mpr (by simp)
  obtain ⟨x', hx', j', hy, _⟩ :=
    (mem_labelledCosets h M S H a _ _).mp ((hf _ _).mpr ha)
  have hdir : H j = H j' := by
    obtain ⟨t, ht⟩ := ht
    apply recover_direction (H j) (H j') (a x j) (w + a x' j') s t ht
    intro u
    rw [← fibre_at_label hh hm S hS H a hx j u, ← hf u (label h M x j), hy]
    rw [fibre_at_label hh hm S hS H a hx' j']
    congr 1
    abel
  have hj : j = j' := hH hdir
  exact ⟨x', hx', hj.symm ▸ hy⟩

end D5.S3.FiniteGroups.CosetActions.AdditiveCosetFiberRigidity
