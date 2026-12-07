/- GID: D5/S3/FiniteGroups/CosetActions/AdditiveCosetFiberRigidity
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/CosetActions/AdditiveCosetFiberRigidity
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Numerical multiplier rigidity for labelled cosets in finite abelian groups. -/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Lean.Elab.Tactic.Omega

/-!
The labelled coset construction underlying Theorem 11 of arXiv:2612.07668v1.
The ambient additive group is arbitrary and finite. The representatives need
not be linear, and the distinct subgroup directions need not have equal sizes.
-/

public section

set_option autoImplicit false

namespace D5.S3.FiniteGroups.CosetActions.AdditiveCosetFiberRigidity

variable {V : Type*} [AddCommGroup V] [Fintype V]

/-- Reduction along the concrete divisibility `M ∣ h * M`. -/
@[expose] def reduction (h M : ℕ) : ZMod (h * M) →+* ZMod M :=
  ZMod.castHom (dvd_mul_left M h) (ZMod M)

/-- The finite union of the cosets at their prescribed cyclic labels. -/
@[expose] noncomputable def labelledCosets (h M : ℕ) (S : Finset (ZMod (h * M)))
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
    exact ⟨x, hx, j, u - a x j, hu, by simp [sub_eq_add_neg, add_left_comm], hy.symm⟩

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
  simp [label, reduction, Nat.cast_mul]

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

omit [Fintype V] in
private theorem affine_mem [DecidableEq V] {W : Type*} [AddCommGroup W] [DecidableEq W]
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

omit [Fintype V] in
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
      have hid : (s • (b + v) - c) - (s • b - c) = s • v := by
        rw [sub_sub_sub_cancel_right, smul_add, add_sub_cancel_left]
      exact hid ▸ hd
    simpa only [ht] using K.zsmul_mem hd t
  · intro v hv
    have hb := (hf (t • c)).mpr (by simpa only [hs, sub_self] using K.zero_mem)
    have hbv := (hf (t • (c + v))).mpr (by simpa only [hs, add_sub_cancel_left] using hv)
    have hd : t • v ∈ H := by
      have hd := H.sub_mem hbv hb
      have hid : (t • (c + v) - b) - (t • c - b) = t • v := by
        rw [sub_sub_sub_cancel_right, smul_add, add_sub_cancel_left]
      exact hid ▸ hd
    simpa only [hs] using H.zsmul_mem hd s

private theorem recover_label [DecidableEq V] {h M : ℕ} (hh : 1 ≤ h) (hm : 0 < M)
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
  change s • label h M x j - z = label h M x' j' at hy
  have hdir : H j = H j' := by
    obtain ⟨t, ht⟩ := ht
    apply recover_direction (H j) (H j') (a x j) (w + a x' j') s t ht
    intro u
    rw [← fibre_at_label hh hm S hS H a hx j u, ← hf u (label h M x j), hy]
    rw [fibre_at_label hh hm S hS H a hx' j']
    rw [sub_sub]
  have hj : j = j' := hH hdir
  exact ⟨x', hx', hj.symm ▸ hy⟩

open scoped Classical in
/-- A unit numerical multiplier of the whole labelled union is one modulo the
number of cyclic slots. Subgroups may have different orders and all anchors
are arbitrary. -/
theorem numerical_multiplier_rigidity (h M : ℕ) (hh : 1 ≤ h) (hm : 0 < M)
    (S : Finset (ZMod (h * M))) (hne : S.Nonempty)
    (hS : Set.InjOn (reduction h M) (S : Set (ZMod (h * M))))
    (H : Fin (h - 1) → AddSubgroup V) (hH : Function.Injective H)
    (a : ZMod (h * M) → Fin (h - 1) → V)
    (s : ℤ) (hs : Nat.Coprime s.natAbs (Fintype.card V * (h * M)))
    (w : V) (z : ZMod (h * M))
    (he : (labelledCosets h M S H a).image (fun p => s • p) =
      (labelledCosets h M S H a).image (fun p => p + (w, z))) :
    (h : ℤ) ∣ s - 1 := by
  classical
  by_cases h1 : h = 1
  · subst h
    exact one_dvd _
  have hsV : Nat.Coprime s.natAbs (Fintype.card V) := hs.of_dvd_right (dvd_mul_right _ _)
  have hsL : Nat.Coprime s.natAbs (h * M) := hs.of_dvd_right (dvd_mul_left _ _)
  by_cases h2 : h = 2
  · have hc : Nat.Coprime s.natAbs 2 := hsL.of_dvd_right (h2 ▸ dvd_mul_right h M)
    have ho : Odd s := Int.natAbs_odd.mp (Nat.coprime_two_right.mp hc)
    subst h
    exact even_iff_two_dvd.mp (even_sub_one.mpr ho)
  have h3 : 3 ≤ h := by omega
  let : NeZero (h * M) := ⟨Nat.ne_of_gt (Nat.mul_pos (by omega) hm)⟩
  obtain ⟨t, ht⟩ := scalar_inverse (V := V) s hsV
  obtain ⟨r, hr⟩ := scalar_inverse (V := ZMod (h * M)) s (by simpa [ZMod.card] using hsL)
  have hinj : Function.Injective (fun p : V × ZMod (h * M) => s • p) := by
    intro p q hpq
    apply Prod.ext
    · have hp := congrArg (fun p : V × ZMod (h * M) => t • p.1) hpq
      change t • (s • p.1) = t • (s • q.1) at hp
      simpa only [ht] using hp
    · have hp := congrArg (fun p : V × ZMod (h * M) => r • p.2) hpq
      change r • (s • p.2) = r • (s • q.2) at hp
      simpa only [hr] using hp
  obtain ⟨x, hx⟩ := hne
  let j₁ : Fin (h - 1) := ⟨0, by omega⟩
  let j₂ : Fin (h - 1) := ⟨1, by omega⟩
  obtain ⟨x₁, hx₁, hy₁⟩ := recover_label hh hm S hS H hH a s w z ⟨t, ht⟩ hinj he hx j₁
  obtain ⟨x₂, hx₂, hy₂⟩ := recover_label hh hm S hS H hH a s w z ⟨t, ht⟩ hinj he hx j₂
  have hred₁ := congrArg (reduction h M) hy₁
  have hred₂ := congrArg (reduction h M) hy₂
  simp only [map_sub, map_zsmul, reduction_label] at hred₁ hred₂
  have hxx : x₁ = x₂ := hS hx₁ hx₂ (hred₁.symm.trans hred₂)
  subst x₂
  have hy₁' : s • x + s • (M : ZMod (h * M)) - z = x₁ + (M : ZMod (h * M)) := by
    simpa only [label, j₁, Nat.zero_add, Nat.one_mul, smul_add] using hy₁
  have hy₂' : (s • x + s • (M : ZMod (h * M)) - z) + s • (M : ZMod (h * M)) =
      (x₁ + (M : ZMod (h * M))) + (M : ZMod (h * M)) := by
    simpa [label, j₂, Nat.cast_mul, two_mul, smul_add, sub_eq_add_neg,
      add_assoc, add_comm, add_left_comm] using hy₂
  rw [hy₁'] at hy₂'
  have hfix : s • (M : ZMod (h * M)) = (M : ZMod (h * M)) := add_left_cancel hy₂'
  have hzero : (((s - 1) * (M : ℤ) : ℤ) : ZMod (h * M)) = 0 := by
    rw [Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_natCast, sub_mul, one_mul,
      ← zsmul_eq_mul, hfix, sub_self]
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
  rw [Nat.cast_mul] at hd
  exact (mul_dvd_mul_iff_right (by exact_mod_cast (Nat.ne_of_gt hm))).mp hd

end D5.S3.FiniteGroups.CosetActions.AdditiveCosetFiberRigidity
