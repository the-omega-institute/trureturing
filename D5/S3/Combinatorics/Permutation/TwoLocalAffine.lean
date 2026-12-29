/- GID: D5/S3/Combinatorics/Permutation/TwoLocalAffine
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/TwoLocalAffine
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Two-input Boolean permutations are affine, and commonly relabeled families have affine relative subgroups with a half-carrier fixed-point bound. -/

import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Two-input Boolean permutations

A bijection makes each output bit balanced. When a gate reads two distinct coordinates,
its truth table is also balanced. The coordinatewise affine representations then assemble
into a single affine equivalence.
-/

universe u v

namespace D5.S3.Combinatorics.Permutation.TwoLocalAffine

/-- The binary words indexed by the input or output coordinates. -/
abbrev Word (I : Type u) := I → ZMod 2

/-- At each output, a gate reads a pair of input coordinates, with repetition allowed. -/
def TwoLocal {I : Type u} (e : Equiv.Perm (Word I)) : Prop :=
  ∀ o, ∃ a b : I, ∃ g : ZMod 2 × ZMod 2 → ZMod 2, ∀ x, e x o = g (x a, x b)

private theorem unary_affine :
    ∀ f : ZMod 2 → ZMod 2, ∀ a, f a = (f 1 - f 0) * a + f 0 := by decide

private theorem balanced_gate_affine :
    ∀ g : ZMod 2 × ZMod 2 → ZMod 2,
      Fintype.card {p // g p = 0} = Fintype.card {p // g p = 1} →
      ∀ a b, g (a, b) = (g (1, 0) - g (0, 0)) * a +
        (g (0, 1) - g (0, 0)) * b + g (0, 0) := by decide

private noncomputable def pairCoordinates {I : Type u} (a b : I) (hab : a ≠ b) :
    Word I ≃ (ZMod 2 × ZMod 2) × ({i : I // i ≠ a ∧ i ≠ b} → ZMod 2) := by
  classical
  refine
    { toFun := fun x => ((x a, x b), fun i => x i)
      invFun := fun p i => if ha : i = a then p.1.1 else
        if hb : i = b then p.1.2 else p.2 ⟨i, ha, hb⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    funext i
    by_cases ha : i = a
    · subst i
      simp
    by_cases hb : i = b
    · subst i
      simp [hab.symm]
    simp [ha, hb]
  · intro p
    refine Prod.ext (Prod.ext (by simp) (by simp [hab.symm])) ?_
    funext i
    simp [i.property.1, i.property.2]

private theorem balance {I : Type u} [Finite I] (e : Equiv.Perm (Word I))
    (o a b : I) (hab : a ≠ b) (g : ZMod 2 × ZMod 2 → ZMod 2)
    (hg : ∀ x, e x o = g (x a, x b)) :
    Fintype.card {p // g p = 0} = Fintype.card {p // g p = 1} := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let R : Type u := {i : I // i ≠ a ∧ i ≠ b} → ZMod 2
  let fibers (k : ZMod 2) : {x : Word I // e x o = k} ≃ {p // g p = k} × R :=
    ((pairCoordinates a b hab).subtypeEquiv
      (q := fun p => g p.1 = k) (fun x => by rw [hg]; rfl)).trans
      (Equiv.prodSubtypeFstEquivSubtypeProd (α := ZMod 2 × ZMod 2) (β := R) (p := fun p => g p = k))
  let addBit : Equiv.Perm (Word I) := Equiv.addRight (Pi.single o 1)
  let changeFiber : {x : Word I // e x o = 0} ≃ {x : Word I // e x o = 1} :=
    ((e.trans addBit).trans e.symm).subtypeEquiv (fun x => by
      change e x o = 0 ↔ e (e.symm (addBit (e x))) o = 1
      simp only [Equiv.apply_symm_apply]
      change e x o = 0 ↔ e x o + (Pi.single o 1 : Word I) o = 1
      rw [Pi.single_eq_same]
      constructor <;> intro h
      · rw [h, zero_add]
      · exact add_right_cancel (h.trans (zero_add _).symm))
  let _ : Fintype R := Fintype.ofFinite R
  have hcard := Fintype.card_congr ((fibers 0).symm.trans (changeFiber.trans (fibers 1)))
  rw [Fintype.card_prod, Fintype.card_prod] at hcard
  exact Nat.eq_of_mul_eq_mul_right (Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩) hcard

private theorem affine_coordinate {I : Type u} [Finite I] (e : Equiv.Perm (Word I))
    (he : TwoLocal e) (o : I) :
    ∃ a b : I, ∃ s t c : ZMod 2, ∀ x, e x o = s * x a + t * x b + c := by
  obtain ⟨a, b, g, hg⟩ := he o
  by_cases hab : a = b
  · subst b
    refine ⟨a, a, g (1, 1) - g (0, 0), 0, g (0, 0), fun x => ?_⟩
    rw [hg, zero_mul, add_zero]
    exact unary_affine (fun i => g (i, i)) (x a)
  · exact ⟨a, b, g (1, 0) - g (0, 0), g (0, 1) - g (0, 0), g (0, 0),
      fun x => (hg x).trans (balanced_gate_affine g (balance e o a b hab g hg) (x a) (x b))⟩

/-- A permutation given by two-input binary gates is affine. -/
theorem two_local_affine {I : Type u} [Finite I] (e : Equiv.Perm (Word I))
    (he : TwoLocal e) : ∃ A : Word I ≃ᵃ[ZMod 2] Word I, A.toEquiv = e := by
  classical
  choose a b s t c h using affine_coordinate e he
  let L : Word I →ₗ[ZMod 2] Word I :=
    { toFun := fun x o => s o * x (a o) + t o * x (b o)
      map_add' := fun x y => by
        funext o
        change s o * (x (a o) + y (a o)) + t o * (x (b o) + y (b o)) =
          (s o * x (a o) + t o * x (b o)) + (s o * y (a o) + t o * y (b o))
        simp only [mul_add]
        ac_rfl
      map_smul' := fun r x => by
        funext o
        change s o * (r * x (a o)) + t o * (r * x (b o)) =
          r * (s o * x (a o) + t o * x (b o))
        rw [mul_add]
        ac_rfl }
  have hL : ∀ x, L x + c = e x := fun x => funext fun o => (h o x).symm
  have hbij : Function.Bijective L := by
    have hl : (L : Word I → Word I) = fun x => e x - c := by
      funext x
      rw [← hL, add_sub_cancel_right]
    rw [hl]
    exact (Equiv.subRight c).bijective.comp e.bijective
  refine ⟨AffineEquiv.ofLinearEquiv (LinearEquiv.ofBijective L hbij) 0 c, ?_⟩
  ext x o
  change (L (x - 0) + c) o = e x o
  rw [sub_zero, hL]

/-- A nonidentity affine equivalence of a finite affine space fixes at most half its points. -/
private theorem fixed_bound {K V P : Type*} [Ring K] [AddCommGroup V] [Module K V]
    [AddTorsor V P] [Finite P] (A : P ≃ᵃ[K] P) (hne : A ≠ 1) :
    2 * Nat.card {p : P // A p = p} ≤ Nat.card P := by
  classical
  by_cases hfixed : Nonempty {p : P // A p = p}
  · obtain ⟨⟨p, hp⟩⟩ := hfixed
    have hmoved : ∃ z, A z ≠ z := by
      by_contra! hall
      exact hne (DFunLike.ext _ _ hall)
    obtain ⟨z, hz⟩ := hmoved
    let d := z -ᵥ p
    have hd : A.linear d ≠ d := by
      intro h
      apply hz
      rw [← vsub_vadd z p, A.map_vadd, hp, h]
    have hmove (x : {p : P // A p = p}) : A (d +ᵥ x.val) ≠ d +ᵥ x.val := by
      rw [A.map_vadd, x.property]
      exact fun h => hd (vadd_right_cancel _ h)
    let T := {p : P // A p = p}
    let f : T ⊕ T → P := Sum.elim Subtype.val (fun x => d +ᵥ x.val)
    have hf : Function.Injective f := by
      intro x y h
      cases x with
      | inl x =>
        cases y with
        | inl y => exact congrArg Sum.inl (Subtype.ext h)
        | inr y =>
          change x.val = d +ᵥ y.val at h
          exact (hmove y (by rw [← h, x.property])).elim
      | inr x =>
        cases y with
        | inl y =>
          change d +ᵥ x.val = y.val at h
          exact (hmove x (by rw [h, y.property])).elim
        | inr y =>
          exact congrArg Sum.inr (Subtype.ext ((AddAction.injective d) h))
    simpa [T, Nat.card_sum, two_mul] using Nat.card_le_card_of_injective f hf
  · let _ : IsEmpty {p : P // A p = p} := not_nonempty_iff.mp hfixed
    simp

private def forgetAffine {K V P : Type*} [Ring K] [AddCommGroup V] [Module K V]
    [AddTorsor V P] : (P ≃ᵃ[K] P) →* Equiv.Perm P where
  toFun := AffineEquiv.toEquiv
  map_one' := rfl
  map_mul' := fun _ _ => rfl

/-- A common input relabeling and a common output relabeling need not agree. -/
def relabel {U : Type v} {I : Type u} (input output : U ≃ Word I) (p : Equiv.Perm U) :
    Equiv.Perm (Word I) :=
  (input.symm.trans p).trans output

private theorem relative_input {U : Type v} {I : Type u} (input output : U ≃ Word I)
    (r p : Equiv.Perm U) :
    input.permCongr (r⁻¹ * p) = (relabel input output r)⁻¹ * relabel input output p := by
  ext x o
  simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply, relabel]

private theorem relative_output {U : Type v} {I : Type u} (input output : U ≃ Word I)
    (r p : Equiv.Perm U) :
    output.permCongr (p * r⁻¹) = relabel input output p * (relabel input output r)⁻¹ := by
  ext x o
  simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply, relabel]

/-- Under the given relabeling, every subgroup element is affine and every nonidentity
element fixes at most half the original carrier. -/
def AffineGroupBound {U : Type v} {I : Type u} (e : U ≃ Word I)
    (G : Subgroup (Equiv.Perm U)) : Prop :=
  ∀ p ∈ G, (∃ A : Word I ≃ᵃ[ZMod 2] Word I, A.toEquiv = e.permCongr p) ∧
    (p ≠ 1 → 2 * Nat.card {x : U // p x = x} ≤ Nat.card U)

private theorem groupBound_of_generators {U : Type v} {I : Type u} [Finite I]
    (e : U ≃ Word I) (s : Set (Equiv.Perm U))
    (hs : ∀ p ∈ s, ∃ A : Word I ≃ᵃ[ZMod 2] Word I, A.toEquiv = e.permCongr p) :
    AffineGroupBound e (Subgroup.closure s) := by
  let H : (Word I ≃ᵃ[ZMod 2] Word I) →* Equiv.Perm (Word I) := forgetAffine
  let C := e.permCongrHom.toMonoidHom
  have hG : Subgroup.closure s ≤ H.range.comap C :=
    (Subgroup.closure_le _).mpr fun p hp => (MonoidHom.mem_range).mpr (hs p hp)
  intro p hp
  obtain ⟨A, hA⟩ := (MonoidHom.mem_range).mp (hG hp)
  change A.toEquiv = e.permCongr p at hA
  refine ⟨⟨A, hA⟩, fun hp' => ?_⟩
  have hA' : A ≠ 1 := by
    intro h
    have hC : e.permCongrHom p = 1 := by
      change e.permCongr p = 1
      rw [← hA, h]
      rfl
    exact hp' (e.permCongrHom.injective (hC.trans (e.permCongrHom.map_one).symm))
  let fixedEquiv : {x : U // p x = x} ≃ {x : Word I // A x = x} :=
    e.subtypeEquiv fun x => by
      change p x = x ↔ A.toEquiv (e x) = e x
      rw [hA]
      simp [Equiv.permCongr_apply, e.apply_eq_iff_eq]
  rw [Nat.card_congr fixedEquiv, Nat.card_congr e]
  exact fixed_bound A hA'

/-- The two conventions for the subgroup generated by relative permutations use
the input and output relabelings, respectively. -/
theorem relative_groups {U : Type v} {I : Type u} [Finite I] (input output : U ≃ Word I)
    (s : Set (Equiv.Perm U)) (r : Equiv.Perm U) (hr : r ∈ s)
    (hs : ∀ p ∈ s, TwoLocal (relabel input output p)) :
    AffineGroupBound input (Subgroup.closure ((fun p => r⁻¹ * p) '' s)) ∧
      AffineGroupBound output (Subgroup.closure ((fun p => p * r⁻¹) '' s)) := by
  obtain ⟨R, hR⟩ := two_local_affine _ (hs r hr)
  constructor
  · apply groupBound_of_generators
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨P, hP⟩ := two_local_affine _ (hs p hp)
    use R⁻¹ * P
    rw [relative_input, ← hR, ← hP]
    rfl
  · apply groupBound_of_generators
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨P, hP⟩ := two_local_affine _ (hs p hp)
    use P * R⁻¹
    rw [relative_output, ← hR, ← hP]
    rfl

end D5.S3.Combinatorics.Permutation.TwoLocalAffine
