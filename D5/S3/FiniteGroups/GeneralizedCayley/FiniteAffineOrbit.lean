/- GID: D5/S3/FiniteGroups/GeneralizedCayley/FiniteAffineOrbit
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/GeneralizedCayley/FiniteAffineOrbit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite affine orbit surjectivity over ZMod 2 is equivalent to the universal stabilizer witness criterion. -/

/- The §3.9 escape audit is unfinished. See https://github.com/the-omega-institute/trureturing/issues/40671. -/

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases

/-! The orbit of zero for a finite affine action over the two-element field. -/

open scoped BigOperators

/-! Count affine orbits over the binary field using stabilizers of dual vectors. -/

set_option autoImplicit false

namespace D5.S3.FiniteGroups.GeneralizedCayley.FiniteAffineOrbit

local notation "F₂" => ZMod 2

private def sign (x : F₂) : ℤ := if x = 0 then 1 else -1

private theorem eq_one_of_ne_zero {x : F₂} (hx : x ≠ 0) : x = 1 := by
  fin_cases x <;> first | rfl | exact (hx rfl).elim

private theorem sign_add_one (x : F₂) : sign (x + 1) = -sign x := by
  fin_cases x <;> decide

private theorem sum_eq_zero_of_flip {X : Type*} [Fintype X]
    (e : Equiv.Perm X) (f : X → ℤ) (h : ∀ x, f (e x) = -f x) :
    ∑ x, f x = 0 := by
  have hsum := Equiv.sum_comp e f
  simp only [h, Finset.sum_neg_distrib] at hsum
  omega

variable {G V : Type*} [Group G] [AddCommGroup V] [Module F₂ V]

@[instance_reducible] private def affineAction (T : G →* V ≃ₗ[F₂] V) (b : G → V)
    (hb : ∀ g h, b (g * h) = b g + T g (b h)) : MulAction G V where
  smul g v := b g + T g v
  one_smul v := by
    have h : b 1 = b 1 + b 1 := by simpa using hb 1 1
    have h₀ : b 1 = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
    change b 1 + T 1 v = v
    simp [h₀]
  mul_smul g h v := by
    change b (g * h) + T (g * h) v = b g + T g (b h + T h v)
    simp [hb, LinearEquiv.mul_apply, add_assoc]

private def dualStabilizer (T : G →* V ≃ₗ[F₂] V) (ℓ : Module.Dual F₂ V) :
    Subgroup G where
  carrier := {g | ∀ v, ℓ (T g v) = ℓ v}
  one_mem' := by intro v; simp
  mul_mem' := by
    intro g h hg hh v
    rw [map_mul, LinearEquiv.mul_apply, hg, hh]
  inv_mem' := by
    intro g hg v
    simpa [← LinearEquiv.mul_apply, ← map_mul] using (hg (T g⁻¹ v)).symm

private theorem mem_dualStabilizer_iff (T : G →* V ≃ₗ[F₂] V) (g : G)
    (ℓ : Module.Dual F₂ V) :
    g ∈ dualStabilizer T ℓ ↔
      ℓ ∈ (LinearMap.range (LinearMap.id - (T g).toLinearMap)).dualAnnihilator := by
  rw [Submodule.mem_dualAnnihilator]
  change (∀ v, ℓ (T g v) = ℓ v) ↔ _
  constructor
  · rintro h _ ⟨v, rfl⟩
    simp [h v]
  · intro h v
    exact (sub_eq_zero.mp (by simpa using h _ ⟨v, rfl⟩)).symm

-- A nonempty fiber is a translate of the kernel.
-- For an empty fiber, translation by a separating functional cancels the signs.
private theorem card_fiber_eq_signed_sum [Finite V] (L : V →ₗ[F₂] V) (w : V)
    [Fintype {v // L v = w}] [Fintype (LinearMap.range L).dualAnnihilator] :
    (Fintype.card {v // L v = w} : ℤ) =
      ∑ ℓ : (LinearMap.range L).dualAnnihilator, sign (ℓ.1 w) := by
  classical
  by_cases hw : w ∈ LinearMap.range L
  · obtain ⟨v, hv⟩ := hw
    let e : {u // L u = w} ≃ LinearMap.ker L :=
      { toFun := fun u => ⟨u - v, by simp [u.property, hv]⟩
        invFun := fun u => ⟨u + v, by simp [LinearMap.mem_ker.mp u.property, hv]⟩
        left_inv := by intro u; ext; simp
        right_inv := by intro u; ext; simp }
    let : Fintype (LinearMap.ker L) := Fintype.ofFinite _
    let : Module.Finite F₂ V := Module.Finite.of_finite
    have hrank : Module.finrank F₂ (LinearMap.ker L) =
        Module.finrank F₂ (LinearMap.range L).dualAnnihilator := by
      have hker := L.finrank_range_add_finrank_ker
      have hann := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range L)
      omega
    have hcard : Fintype.card {u // L u = w} =
        Fintype.card (LinearMap.range L).dualAnnihilator := by
      rw [Fintype.card_congr e, Module.card_eq_pow_finrank (K := F₂) (V := LinearMap.ker L),
        Module.card_eq_pow_finrank (K := F₂) (V := (LinearMap.range L).dualAnnihilator), hrank]
    have hsign (ℓ : (LinearMap.range L).dualAnnihilator) : sign (ℓ.1 w) = 1 := by
      rw [(Submodule.mem_dualAnnihilator ℓ.1).mp ℓ.2 w ⟨v, hv⟩]
      rfl
    simpa [hsign] using congrArg (fun n : ℕ => (n : ℤ)) hcard
  · have : IsEmpty {v // L v = w} := ⟨fun v => hw ⟨v.1, v.2⟩⟩
    obtain ⟨ℓ, hℓ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hw inferInstance
    let detector : (LinearMap.range L).dualAnnihilator :=
      ⟨ℓ, (Submodule.mem_dualAnnihilator ℓ).mpr fun v hv => by
        have hm : ℓ v ∈ (LinearMap.range L).map ℓ := ⟨v, hv, rfl⟩
        simpa [hmap] using hm⟩
    simp only [Fintype.card_eq_zero, Nat.cast_zero]
    symm
    apply sum_eq_zero_of_flip (Equiv.addRight detector)
    intro φ
    change sign (φ.1 w + ℓ w) = -sign (φ.1 w)
    rw [eq_one_of_ne_zero hℓ, sign_add_one]

private theorem sum_stabilizer (T : G →* V ≃ₗ[F₂] V) (b : G → V)
    (hb : ∀ g h, b (g * h) = b g + T g (b h)) (ℓ : Module.Dual F₂ V)
    [Fintype (dualStabilizer T ℓ)] [Decidable (∃ g ∈ dualStabilizer T ℓ, ℓ (b g) = 1)] :
    (∑ g : dualStabilizer T ℓ, sign (ℓ (b g))) =
      if ∃ g ∈ dualStabilizer T ℓ, ℓ (b g) = 1 then 0
      else (Fintype.card (dualStabilizer T ℓ) : ℤ) := by
  classical
  split_ifs with h
  · obtain ⟨g, hg, hg₁⟩ := h
    apply sum_eq_zero_of_flip (Equiv.mulLeft ⟨g, hg⟩)
    intro x
    change sign (ℓ (b (g * x.1))) = -sign (ℓ (b x.1))
    have hfix : ℓ (T g (b x.1)) = ℓ (b x.1) := hg _
    rw [hb, map_add, hg₁, hfix, add_comm, sign_add_one]
  · have hsign (g : dualStabilizer T ℓ) : sign (ℓ (b g)) = 1 := by
      have hzero : ℓ (b g) = 0 := by
        by_contra hn
        exact h ⟨g, g.2, eq_one_of_ne_zero hn⟩
      simp [sign, hzero]
    simp [hsign]

/-- A cocycle for a finite linear action over `ZMod 2` is surjective exactly when
each nonzero linear functional detects a translation in its linear stabilizer. -/
theorem surjective_iff [Finite G] [Finite V]
    (T : G →* V ≃ₗ[ZMod 2] V) (b : G → V)
    (hb : ∀ g h, b (g * h) = b g + T g (b h)) :
    Function.Surjective b ↔
      ∀ ℓ : V →ₗ[ZMod 2] ZMod 2, ℓ ≠ 0 →
        ∃ g : G, (∀ v, ℓ (T g v) = ℓ v) ∧ ℓ (b g) = 1 := by
  classical
  let : MulAction G V := affineAction T b hb
  let : Fintype G := Fintype.ofFinite G
  let : Fintype V := Fintype.ofFinite V
  let : Finite (Module.Dual F₂ V) :=
    Finite.of_injective (fun f : Module.Dual F₂ V => (f : V → F₂))
      DFunLike.coe_injective
  let : Fintype (Module.Dual F₂ V) := Fintype.ofFinite _
  let Ω := Quotient (MulAction.orbitRel G V)
  let : Fintype Ω := Fintype.ofFinite _
  let (g : G) : Fintype (MulAction.fixedBy V g) := Fintype.ofFinite _
  let (ℓ : Module.Dual F₂ V) : Fintype (dualStabilizer T ℓ) := Fintype.ofFinite _
  let contribution (ℓ : Module.Dual F₂ V) : ℤ :=
    if ∃ g ∈ dualStabilizer T ℓ, ℓ (b g) = 1 then 0
    else Fintype.card (dualStabilizer T ℓ)
  have hsum : (Fintype.card Ω : ℤ) * Fintype.card G = ∑ ℓ, contribution ℓ := by
    have hburn := congrArg (fun n : ℕ => (n : ℤ))
      (MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G V)
    push_cast at hburn
    rw [← hburn]
    calc
      _ = ∑ g : G, ∑ ℓ : Module.Dual F₂ V,
          if g ∈ dualStabilizer T ℓ then sign (ℓ (b g)) else 0 := by
        apply Finset.sum_congr rfl
        intro g _
        let L : V →ₗ[F₂] V := LinearMap.id - (T g).toLinearMap
        let : Fintype {v // L v = b g} := Fintype.ofFinite _
        let : Fintype (LinearMap.range L).dualAnnihilator := Fintype.ofFinite _
        have e : MulAction.fixedBy V g ≃ {v // L v = b g} :=
          Equiv.subtypeEquivRight fun v => by
            change b g + T g v = v ↔ v - T g v = b g
            rw [sub_eq_iff_eq_add, eq_comm]
        rw [Fintype.card_congr e, card_fiber_eq_signed_sum]
        simp only [mem_dualStabilizer_iff, Finset.sum_ite,
          Finset.sum_const_zero, add_zero]
        symm
        apply Finset.sum_subtype _ (p := fun ℓ => ℓ ∈ (LinearMap.range L).dualAnnihilator)
        intro ℓ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, L]
      _ = ∑ ℓ, contribution ℓ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro ℓ _
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        calc
          _ = ∑ g : dualStabilizer T ℓ, sign (ℓ (b g)) := by
            apply Finset.sum_subtype
            simp
          _ = contribution ℓ := by
            simpa only [contribution] using sum_stabilizer T b hb ℓ
  have hzero : contribution 0 = Fintype.card G := by
    have e : dualStabilizer T (0 : Module.Dual F₂ V) ≃ G :=
      Equiv.subtypeUnivEquiv fun _ => by intro v; simp
    simp [contribution, Fintype.card_congr e]
  have hnonneg (ℓ : Module.Dual F₂ V) : 0 ≤ contribution ℓ := by
    dsimp [contribution]
    split <;> positivity
  have hcard : Fintype.card Ω = 1 ↔ Function.Surjective b := by
    have hq (v : V) : (Quotient.mk'' v : Ω) = Quotient.mk'' (0 : V) ↔ ∃ g, b g = v := by
      rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      exact exists_congr fun g => by
        change b g + T g 0 = v ↔ _
        simp
    rw [Fintype.card_eq_one_iff]
    constructor
    · rintro ⟨q, hq'⟩ v
      exact (hq v).mp ((hq' _).trans (hq' _).symm)
    · intro hs
      refine ⟨Quotient.mk'' (0 : V), ?_⟩
      intro q
      induction q using Quotient.inductionOn with
      | _ v => exact (hq v).mpr (hs v)
  rw [← hcard]
  constructor
  · intro hc ℓ hn
    by_contra hno
    change ¬∃ g ∈ dualStabilizer T ℓ, ℓ (b g) = 1 at hno
    have hp : 0 < contribution ℓ := by
      simp only [contribution, ite_eq_right hno, Nat.cast_pos]
      exact Fintype.card_pos
    have hpos : 0 < ∑ φ ∈ Finset.univ.erase 0, contribution φ :=
      Finset.sum_pos' (fun φ _ => hnonneg φ) ⟨ℓ, by simp [hn], hp⟩
    rw [hc, Nat.cast_one, one_mul,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ 0), hzero] at hsum
    omega
  · intro h
    have hsum' : ∑ ℓ, contribution ℓ = contribution 0 := by
      apply Finset.sum_eq_single 0
      · intro ℓ _ hn
        have hw : ∃ g ∈ dualStabilizer T ℓ, ℓ (b g) = 1 := h ℓ hn
        simp [contribution, hw]
      · simp
    rw [hsum', hzero] at hsum
    have hmul : (Fintype.card Ω : ℤ) * Fintype.card G = 1 * Fintype.card G := by
      simpa only [one_mul] using hsum
    have hg : (Fintype.card G : ℤ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    exact_mod_cast mul_right_cancel₀ hg hmul

end D5.S3.FiniteGroups.GeneralizedCayley.FiniteAffineOrbit
