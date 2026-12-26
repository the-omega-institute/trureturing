/- GID: D5/S3/Quantum/Algebra/AffineWalsh/ResetWreathDivision
   generality: G
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/ResetWreathDivision
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Each scalar affine monoid divides the regular wreath product of its resets by its affine units. -/

import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Option

namespace D5.S3.Quantum.Algebra.AffineWalsh.AffineReset

open AffineMap

variable {K : Type*} [Field K]

/-- The identity and all constant affine maps, under composition. -/
def resets : Submonoid (K →ᵃ[K] K) where
  carrier := {f | f = 1 ∨ ∃ x : K, f = AffineMap.const K K x}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro f g (rfl | ⟨x, rfl⟩) (rfl | ⟨y, rfl⟩)
    · exact Or.inl (by simp)
    · exact Or.inr ⟨y, by simp⟩
    · exact Or.inr ⟨x, by simp⟩
    · exact Or.inr ⟨x, by ext; rfl⟩

/-- Every element of the reset monoid is idempotent. -/
private theorem reset_idempotent (r : resets (K := K)) : r * r = r := by
  apply Subtype.ext
  rcases r.prop with h | ⟨x, h⟩
  · simp [h]
  · rw [show ((r * r : resets (K := K)) : K →ᵃ[K] K) = (r : K →ᵃ[K] K) * r from rfl, h]
    ext
    rfl

/-- Every scalar affine endomorphism is the composite of a reset and an invertible affine map. -/
private theorem reset_affine_surjective :
    Function.Surjective (fun (p : resets (K := K) × (K ≃ᵃ[K] K)) =>
      (p.1 : K →ᵃ[K] K) * (p.2 : K →ᵃ[K] K)) := by
  intro f
  let a := f.linear 1
  let b := f 0
  have hf (x : K) : f x = x * a + b := by
    have hx : f x = f.linear x + b := by
      have hz : f (x + 0) = f.linear x + f 0 := by
        rw [← vadd_eq_add, AffineMap.map_vadd]
        rfl
      simpa [b] using hz
    rw [hx]
    congr 1
    have h := f.linear.map_smul x (1 : K)
    simpa [smul_eq_mul, a] using h
  by_cases ha : a = 0
  · refine ⟨(⟨AffineMap.const K K b, Or.inr ⟨b, rfl⟩⟩, AffineEquiv.refl K K), ?_⟩
    ext x
    change b = f x
    rw [hf, ha, mul_zero, zero_add]
  · have hb : Function.Bijective f := by
      constructor
      · intro x y h
        have hxy : x * a = y * a := by simpa only [hf, add_left_inj] using h
        exact mul_right_cancel₀ ha hxy
      · intro y
        refine ⟨(y-b)/a, ?_⟩
        rw [hf, div_mul_cancel₀ _ ha, sub_add_cancel]
    refine ⟨(1, AffineEquiv.ofBijective hb), ?_⟩
    ext x
    rfl



private abbrev AffineUnit (K : Type*) [Field K] := K ≃ᵃ[K] K

private def liftPair (r : resets (K := K)) (g : AffineUnit K) :
    Function.End (K × AffineUnit K) := fun x => (r.val (g x.1), g * x.2)

private theorem conjugate_reset (g : AffineUnit K) (r : resets (K := K)) :
    ((g : K →ᵃ[K] K) * (r : K →ᵃ[K] K) * (g.symm : K →ᵃ[K] K)) ∈ resets := by
  rcases r.property with h | ⟨x,h⟩
  · left
    rw [h, mul_one]
    ext y
    exact g.apply_symm_apply y
  · right
    refine ⟨g x, ?_⟩
    rw [h]
    ext y
    rfl

/-- The action of an affine unit on resets is conjugation. -/
def conjugateReset (g : AffineUnit K) (r : resets (K := K)) : resets (K := K) :=
  ⟨_, conjugate_reset g r⟩

def liftMonoid : Submonoid (Function.End (K × AffineUnit K)) where
  carrier := Set.range fun p : resets (K := K) × AffineUnit K => liftPair p.1 p.2
  one_mem' := ⟨(1, 1), by funext x; change (x.1, 1 * x.2) = x; simp⟩
  mul_mem' := by
    rintro _ _ ⟨⟨r, g⟩, rfl⟩ ⟨⟨s, h⟩, rfl⟩
    let sg := conjugateReset g s
    refine ⟨(r * sg, g * h), ?_⟩
    funext x
    change (r.val (g (s.val (g.symm (g (h x.1))))), (g*h)*x.2) =
      (r.val (g (s.val (h x.1))), g*(h*x.2))
    rw [g.symm_apply_apply, mul_assoc]

/-- Lifted pairs are uniquely determined by their action on the enlarged carrier. -/
private theorem liftPair_injective :
    Function.Injective (fun p : resets (K := K) × AffineUnit K => liftPair p.1 p.2) := by
  rintro ⟨r,g⟩ ⟨s,h⟩ he
  have hh := congrArg (fun f : Function.End (K × AffineUnit K) => (f (0,1)).2) he
  change g * 1 = h * 1 at hh
  simp only [mul_one] at hh
  subst h
  congr 1
  apply Subtype.ext
  ext x
  have hx := congrArg (fun f : Function.End (K × AffineUnit K) => (f (g.symm x,1)).1) he
  change r.val (g (g.symm x)) = s.val (g (g.symm x)) at hx
  simpa using hx

/-- The concrete lift has one element for each reset and affine-unit pair. -/
noncomputable def liftCoordinates : (resets (K := K) × AffineUnit K) ≃ liftMonoid (K := K) :=
  Equiv.ofBijective (fun p => ⟨liftPair p.1 p.2, ⟨p, rfl⟩⟩) <| by
    constructor
    · exact fun _ _ h => liftPair_injective (congrArg Subtype.val h)
    · rintro ⟨_, ⟨p, rfl⟩⟩
      exact ⟨p, rfl⟩

private theorem liftCoordinates_mul
    (r s : resets (K := K)) (g h : AffineUnit K) :
    liftCoordinates (r, g) * liftCoordinates (s, h) =
      liftCoordinates (r * conjugateReset g s, g * h) := by
  apply Subtype.ext
  funext x
  change (r.val (g (s.val (h x.1))), g * (h * x.2)) =
    (r.val (g (s.val (g.symm (g (h x.1))))), (g * h) * x.2)
  rw [g.symm_apply_apply, mul_assoc]

/-- The reset–affine semidirect action maps onto all the scalar affine maps. -/
private noncomputable def divideToAffine : liftMonoid (K := K) →* (K →ᵃ[K] K) where
  toFun f := let p := f.property.choose
    p.1.val * (p.2 : K →ᵃ[K] K)
  map_one' := by
    ext x
    let f : liftMonoid (K := K) := 1
    let p := f.property.choose
    have hp := f.property.choose_spec
    have h := congrArg (fun g : Function.End (K × AffineUnit K) => (g (x, 1)).1) hp
    exact h
  map_mul' f g := by
    ext x
    let p := (f*g).property.choose
    let q := f.property.choose
    let s := g.property.choose
    have hp := (f*g).property.choose_spec
    have hq := f.property.choose_spec
    have hs := g.property.choose_spec
    change p.1.val (p.2 x) = q.1.val (q.2 (s.1.val (s.2 x)))
    have hea := congrArg (fun h : Function.End (K × AffineUnit K) => (h (x, 1)).1) hp
    have he2 : (f : Function.End (K × AffineUnit K)) * (g : Function.End (K × AffineUnit K)) =
        liftPair q.1 q.2 * liftPair s.1 s.2 := congrArg₂ (· * ·) hq.symm hs.symm
    exact hea.trans (congrArg (fun a => (a (x, 1)).1) he2)

private theorem divideToAffine_liftCoordinates (r : resets (K := K)) (g : AffineUnit K) :
    divideToAffine (liftCoordinates (r, g)) = r.val * (g : K →ᵃ[K] K) := by
  let l : liftMonoid (K := K) := liftCoordinates (r, g)
  let p := l.property.choose
  have hp : p = (r, g) := liftPair_injective l.property.choose_spec
  change p.1.val * (p.2 : K →ᵃ[K] K) = _
  rw [hp]

private theorem divideToAffine_surjective : Function.Surjective (divideToAffine (K := K)) := by
  intro f
  obtain ⟨⟨r, g⟩, h⟩ := reset_affine_surjective f
  exact ⟨liftCoordinates (r, g), (divideToAffine_liftCoordinates r g).trans h⟩



private def wreathAction (r : AffineUnit K → resets (K := K)) (g : AffineUnit K) :
    Function.End (K × AffineUnit K) := fun x =>
  ((r (g * x.2)).val x.1, g * x.2)

/-- The regular reset wreath product, acting on the scalar field and group register. -/
def regularResetWreath : Submonoid (Function.End (K × AffineUnit K)) where
  carrier := Set.range fun p : (AffineUnit K → resets (K := K)) × AffineUnit K =>
    wreathAction p.1 p.2
  one_mem' := ⟨(fun _ => 1, 1), by funext x; change (x.1, 1 * x.2) = x; simp⟩
  mul_mem' := by
    rintro _ _ ⟨⟨r, g⟩, rfl⟩ ⟨⟨s, h⟩, rfl⟩
    refine ⟨(fun k => r k * s (g⁻¹ * k), g * h), ?_⟩
    funext x
    change ((r ((g * h) * x.2)).val ((s (g⁻¹ * ((g * h) * x.2))).val x.1),
      (g * h) * x.2) = ((r (g * (h * x.2))).val ((s (h * x.2)).val x.1), g * (h * x.2))
    rw [mul_assoc g h, ← mul_assoc g⁻¹ g, inv_mul_cancel, one_mul]

/-- In the regular reset wreath action, an element is idempotent exactly when
its affine-unit coordinate does not change. -/
theorem regularResetWreath_idempotent_iff (f : regularResetWreath (K := K)) :
    f * f = f ↔ (f.val (0, 1)).2 = 1 := by
  obtain ⟨⟨r, g⟩, hr⟩ := f.property
  have hgroup : (f.val (0, 1)).2 = g := by
    rw [← hr]
    simp [wreathAction]
  rw [hgroup]
  constructor
  · intro h
    have hg := congrArg (fun q : regularResetWreath (K := K) => (q.val (0, 1)).2) h
    change (f.val (f.val (0, 1))).2 = (f.val (0, 1)).2 at hg
    rw [← hr] at hg
    simp only [wreathAction, mul_one] at hg
    exact mul_left_cancel (hg.trans (mul_one g).symm)
  · intro h
    have hr1 := hr
    rw [h] at hr1
    apply Subtype.ext
    funext x
    change f.val (f.val x) = f.val x
    rw [← hr1]
    simp only [wreathAction, one_mul]
    exact Prod.ext (congrArg (fun q : resets (K := K) => q.val x.1) (reset_idempotent (r x.2))) rfl

/-- Conjugating by the group coordinate puts the semidirect lift inside the regular wreath. -/
private def intoRegularWreath : liftMonoid (K := K) →* regularResetWreath (K := K) where
  toFun f := ⟨fun x =>
      let y := f.val (x.2 x.1, x.2)
      (y.2.symm y.1, y.2), by
    obtain ⟨⟨r, g⟩, hg⟩ := f.property
    refine ⟨(fun k => conjugateReset k.symm r, g), ?_⟩
    funext x
    rw [← hg]
    change ((g * x.2).symm (r.val ((g * x.2).symm.symm x.1)), (g * x.2)) =
      ((g * x.2).symm (r.val (g (x.2 x.1))), (g * x.2))
    rfl⟩
  map_one' := by
    apply Subtype.ext
    funext x
    exact Prod.ext (x.2.symm_apply_apply x.1) rfl
  map_mul' f g := by
    apply Subtype.ext
    funext x
    change (fun y : K × AffineUnit K =>
        let z := f.val (g.val y)
        (z.2.symm z.1, z.2)) (x.2 x.1, x.2) =
      (fun y : K × AffineUnit K =>
        let z := f.val (y.2 y.1, y.2)
        (z.2.symm z.1, z.2))
          (let y := g.val (x.2 x.1, x.2); (y.2.symm y.1, y.2))
    dsimp only
    rw [AffineEquiv.apply_symm_apply]

private theorem intoRegularWreath_injective : Function.Injective (intoRegularWreath (K := K)) := by
  intro f g h
  apply Subtype.ext
  funext x
  have he := congrArg (fun w : regularResetWreath (K := K) => w.val (x.2.symm x.1, x.2)) h
  change (let y := f.val (x.2 (x.2.symm x.1), x.2); (y.2.symm y.1, y.2)) =
    (let y := g.val (x.2 (x.2.symm x.1), x.2); (y.2.symm y.1, y.2)) at he
  rw [AffineEquiv.apply_symm_apply] at he
  have he' := congrArg (fun y : K × AffineUnit K => (y.2 y.1, y.2)) he
  simpa only [AffineEquiv.apply_symm_apply, Prod.mk.eta] using he'

/-- The concrete conjugation lift embeds in the wreath and its quotient composes the pair. -/
theorem liftMonoid_divides_regularResetWreath :
    (∃ j : liftMonoid (K := K) →* regularResetWreath (K := K), Function.Injective j) ∧
      (∃ q : liftMonoid (K := K) →* (K →ᵃ[K] K), Function.Surjective q ∧
        ∀ (r : resets (K := K)) (g : AffineUnit K),
          q (liftCoordinates (r, g)) = r.val * (g : K →ᵃ[K] K)) ∧
      ∀ (r s : resets (K := K)) (g h : AffineUnit K),
        liftCoordinates (r, g) * liftCoordinates (s, h) =
          liftCoordinates (r * conjugateReset g s, g * h) :=
  ⟨⟨intoRegularWreath, intoRegularWreath_injective⟩,
    ⟨divideToAffine, divideToAffine_surjective, divideToAffine_liftCoordinates⟩,
    liftCoordinates_mul⟩

/-- The scalar affine monoid divides the regular wreath of resets by affine units. -/
theorem scalarAffine_divides_regularResetWreath :
    ∃ (S : Submonoid (Function.End (K × AffineUnit K))),
      (∃ j : S →* regularResetWreath (K := K), Function.Injective j) ∧
      (∃ q : S →* (K →ᵃ[K] K), Function.Surjective q) := by
  obtain ⟨j, ⟨q, hq, _⟩, _⟩ := liftMonoid_divides_regularResetWreath (K := K)
  exact ⟨liftMonoid, j, q, hq⟩

/-- The identity is distinct from all resets, which are indexed by their constant values. -/
theorem resets_card [Finite K] :
    Nat.card (resets (K := K)) = Nat.card K + 1 := by
  let f : Option K → resets (K := K)
    | none => 1
    | some x => ⟨AffineMap.const K K x, Or.inr ⟨x, rfl⟩⟩
  have not_const (x : K) : (1 : K →ᵃ[K] K) ≠ AffineMap.const K K x := by
    intro h
    have h0 : (0 : K) = x := congrArg (fun g : K →ᵃ[K] K => g 0) h
    have h1 : (1 : K) = x := congrArg (fun g : K →ᵃ[K] K => g 1) h
    exact zero_ne_one (h0.trans h1.symm)
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have h := congrArg Subtype.val hab
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some y => exact (not_const y h).elim
      | some x =>
        cases b with
        | none => exact (not_const x h.symm).elim
        | some y =>
          exact congrArg some (congrArg (fun g : K →ᵃ[K] K => g 0) h)
    · rintro ⟨g, rfl | ⟨x, rfl⟩⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some x, rfl⟩
  let : Fintype K := Fintype.ofFinite K
  rw [Nat.card_congr (Equiv.ofBijective f hf).symm, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_option]

/-- The semidirect lift retains both the reset and the invertible scalar affine map. -/
theorem liftMonoid_card [Finite K] :
    Nat.card (liftMonoid (K := K)) = (Nat.card K + 1) * Nat.card (K ≃ᵃ[K] K) := by
  rw [Nat.card_congr (liftCoordinates (K := K)).symm, Nat.card_prod, resets_card]

end D5.S3.Quantum.Algebra.AffineWalsh.AffineReset
