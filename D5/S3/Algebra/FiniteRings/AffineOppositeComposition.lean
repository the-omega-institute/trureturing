/- GID: D5/S3/Algebra/FiniteRings/AffineOppositeComposition
   generality: G
   mirror-B: D5/B/S3/Algebra/FiniteRings/AffineOppositeComposition
   mirror-E: none(waiver:parameterized-finite-affine-fibers)
   anchors: []
   utility: none
   digest: Parametrization and exact counts of simultaneous opposite products of affine line maps. -/

import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.Sum
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Exact fibers of the two opposite compositions of affine self-maps of a field. -/

set_option autoImplicit false

namespace D5.S3.Algebra.FiniteRings.AffineOppositeComposition

section Coordinates

variable {K : Type*} [CommRing K]

/-- Coefficients of an affine map, ordered as multiplier and translation. -/
def affine (a b : K) : K →ᵃ[K] K := AffineMap.lineMap b (a + b)

private theorem affine_apply (a b x : K) : affine a b x = a * x + b := by
  rw [affine, AffineMap.lineMap_apply_ring]
  ring

/-- Every affine self-map of the scalar line has unique multiplier and
translation, recovered by its values at one and zero. -/
def coordinates : (K →ᵃ[K] K) ≃ K × K where
  toFun F := (F 1 - F 0,F 0)
  invFun ab := affine ab.1 ab.2
  left_inv := by
    intro F
    ext x
    rw [affine_apply]
    change (F 1 - F 0)*x+F 0 = F x
    have hx : AffineMap.lineMap (0 : K) 1 x = x := by simp [AffineMap.lineMap_apply_ring]
    calc
      _ = AffineMap.lineMap (F 0) (F 1) x := by
        rw [AffineMap.lineMap_apply_ring]
        ring
      _ = F (AffineMap.lineMap (0 : K) 1 x) := (F.apply_lineMap 0 1 x).symm
      _ = F x := congrArg F hx
  right_inv := by
    rintro ⟨a,b⟩
    apply Prod.ext <;> simp [affine_apply]

private theorem affine_eq_iff {a b a' b' : K} :
    affine a b = affine a' b' ↔ a = a' ∧ b = b' := by
  constructor
  · intro h
    have he : (a,b) = (a',b') := coordinates.symm.injective h
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem affine_comp (s t u v : K) :
    (affine s t).comp (affine u v) = affine (s*u) (s*v+t) := by
  ext x
  simp only [AffineMap.comp_apply, affine_apply]
  ring

/-- Ordered pairs with the specified forward and reverse compositions. -/
abbrev Fiber (P Q : K →ᵃ[K] K) :=
  { AB : (K →ᵃ[K] K) × (K →ᵃ[K] K) //
      AB.2.comp AB.1 = P ∧ AB.1.comp AB.2 = Q }

/-- The first factor's multiplier and translation, and the second factor's
multiplier. The second translation is determined by the forward composition. -/
abbrev Parameters (a b a' d : K) :=
  { uvS : K × K × K //
    a' = a ∧ uvS.1 * uvS.2.2 = a ∧
      d = uvS.1 * b + (1 - a) * uvS.2.1 }

/-- Eliminating the second translation gives a reversible parametrization over
every commutative ring, including constant factors. -/
noncomputable def fiberEquivParameters (a b a' d : K) :
    Fiber (affine a b) (affine a' d) ≃ Parameters a b a' d := by
  classical
  let E : ((K →ᵃ[K] K) × (K →ᵃ[K] K)) ≃ ((K × K) × (K × K)) :=
    Equiv.prodCongr coordinates coordinates
  let D := { AB : (K × K) × (K × K) //
    AB.1.1 * AB.2.1 = a ∧ AB.2.1 * AB.1.2 + AB.2.2 = b ∧
      a' = a ∧ d = AB.1.1*b + (1-a)*AB.1.2 }
  let e : Fiber (affine a b) (affine a' d) ≃ D :=
    E.subtypeEquiv (by
      intro AB
      obtain ⟨⟨⟨u,v⟩,⟨s,t⟩⟩, rfl⟩ := E.symm.surjective AB
      rw [E.apply_symm_apply]
      change ((affine s t).comp (affine u v) = affine a b ∧
        (affine u v).comp (affine s t) = affine a' d) ↔
        u*s = a ∧ s*v+t = b ∧ a' = a ∧ d = u*b+(1-a)*v
      rw [affine_comp, affine_comp, affine_eq_iff, affine_eq_iff, mul_comm s u]
      constructor
      · rintro ⟨⟨ha,hb⟩,ha',hd⟩
        refine ⟨ha,hb,ha'.symm.trans ha,?_⟩
        rw [← hd, ← hb, ← ha]
        ring
      · rintro ⟨ha,hb,rfl,hd⟩
        refine ⟨⟨ha,hb⟩,ha,?_⟩
        rw [hd, ← hb, ← ha]
        ring)
  refine e.trans {
    toFun := fun AB => ⟨(AB.1.1.1,AB.1.1.2,AB.1.2.1),
      AB.2.2.2.1, AB.2.1, AB.2.2.2.2⟩
    invFun := fun p => ⟨((p.1.1,p.1.2.1),(p.1.2.2,b-p.1.2.2*p.1.2.1)),
      p.2.2.1, by ring, p.2.1, p.2.2.2⟩
    left_inv := ?_
    right_inv := ?_ }
  · rintro ⟨⟨⟨u,v⟩,⟨s,t⟩⟩,ha,hb,h'⟩
    apply Subtype.ext
    change ((u,v),(s,b-s*v)) = ((u,v),(s,t))
    rw [← hb, add_sub_cancel_left]
  · intro p
    apply Subtype.ext
    rfl

end Coordinates

variable {K : Type*} [Field K]

private abbrev Slopes (a : K) := { us : K × K // us.1*us.2 = a }

private def parametersEquivSlopes {a b d : K} (ha : a ≠ 1) :
    Parameters a b a d ≃ Slopes a := by
  have hn : 1-a ≠ 0 := sub_ne_zero.mpr ha.symm
  exact {
    toFun := fun r => ⟨(r.1.1,r.1.2.2),r.2.2.1⟩
    invFun := fun us => ⟨(us.1.1,(d-us.1.1*b)/(1-a),us.1.2),rfl,us.2, by
      field_simp
      ring⟩
    left_inv := by
      intro r
      apply Subtype.ext
      change (r.1.1,(d-r.1.1*b)/(1-a),r.1.2.2) = r.1
      have hv : (d-r.1.1*b)/(1-a) = r.1.2.1 :=
        (div_eq_iff hn).2 (by linear_combination r.2.2.2)
      exact Prod.ext rfl (Prod.ext hv rfl)
    right_inv := by intro us; apply Subtype.ext; rfl }

private def slopesEquivUnits {a : K} (ha : a ≠ 0) : Slopes a ≃ Kˣ where
  toFun r := Units.mk0 r.1.1 (fun hn => ha (by simpa [hn] using r.2.symm))
  invFun u := ⟨(u,a/u),by rw [mul_comm, div_mul_cancel₀ _ u.ne_zero]⟩
  left_inv r := by
    apply Subtype.ext
    have hn : r.1.1 ≠ 0 := fun h => ha (by simpa [h] using r.2.symm)
    change (r.1.1,a/r.1.1) = r.1
    exact Prod.ext rfl ((div_eq_iff hn).2 (by simpa only [mul_comm] using r.2.symm))
  right_inv u := Units.ext rfl

private noncomputable def slopesZeroEquivSum : Slopes (0 : K) ≃ K ⊕ Kˣ := by
  classical
  refine {
    toFun := fun r => if hn : r.1.1 = 0 then Sum.inl r.1.2
      else Sum.inr (Units.mk0 r.1.1 hn)
    invFun := fun s => Sum.elim (fun x : K => ⟨(0,x),zero_mul _⟩)
      (fun x : Kˣ => ⟨((x : K),0),mul_zero _⟩) s
    left_inv := ?_
    right_inv := ?_ }
  · rintro ⟨⟨u,s⟩,h⟩
    change u*s = 0 at h
    rcases mul_eq_zero.mp h with e | e
    · subst u
      simp
    · subst s
      by_cases hz : u=0 <;> simp [hz]
  · rintro (s | u)
    · simp
    · simp [u.ne_zero, Units.mk0_val]

private def identityParametersEquiv : Parameters (1 : K) 0 1 0 ≃ Kˣ × K := by
  let e := slopesEquivUnits (K := K) one_ne_zero
  exact {
    toFun := fun r => (e ⟨(r.1.1,r.1.2.2),r.2.2.1⟩,r.1.2.1)
    invFun := fun z => ⟨((e.symm z.1).1.1,z.2,(e.symm z.1).1.2),rfl,
      (e.symm z.1).2,by simp⟩
    left_inv := by
      intro r
      apply Subtype.ext
      simp
    right_inv := by intro z; simp }

private def translationParametersEquiv {b d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    Parameters (1 : K) b 1 d ≃ K := by
  let u := d/b
  have hu : u ≠ 0 := div_ne_zero hd hb
  refine {
    toFun := fun p => p.1.2.1
    invFun := fun v => ⟨(u,v,u⁻¹),rfl,mul_inv_cancel₀ hu,by
      simp [u, hb]⟩
    left_inv := ?_
    right_inv := fun _ => rfl }
  intro p
  have he : p.1.1 = u := by
    have h : d = p.1.1*b := by simpa using p.2.2.2
    exact (eq_div_iff hb).2 h.symm
  have hs : u⁻¹ = p.1.2.2 := by
    have hprod : p.1.2.2 * u = 1 := by
      rw [mul_comm,← he,p.2.2.1]
    exact (by simpa only [one_mul] using (eq_mul_inv_iff_mul_eq₀ hu).mpr hprod :
      p.1.2.2 = u⁻¹).symm
  apply Subtype.ext
  change (u,p.1.2.1,u⁻¹) = p.1
  exact Prod.ext he.symm (Prod.ext rfl hs)

/-- Exact realizability of the ordered pair of compositions over a field. -/
theorem fiber_nonempty_iff (a b a' d : K) :
    Nonempty (Fiber (affine a b) (affine a' d)) ↔
      a' = a ∧ (a = 1 → (b = 0 ↔ d = 0)) := by
  let e := fiberEquivParameters a b a' d
  constructor
  · rintro ⟨r⟩
    have hp := (e r).2
    refine ⟨hp.1,fun ha => ?_⟩
    have hv : d = (e r).1.1*b := by simpa [ha] using hp.2.2
    have hu : (e r).1.1 ≠ 0 := by
      intro h
      have hm := hp.2.1
      rw [h,zero_mul,ha] at hm
      exact zero_ne_one hm
    rw [hv,mul_eq_zero]
    simp [hu]
  · rintro ⟨hEq, h⟩
    subst a'
    by_cases ha : a=1
    · subst a
      by_cases hb : b=0
      · have hd := (h rfl).mp hb
        subst b
        subst d
        exact ⟨e.symm (identityParametersEquiv.symm (1,0))⟩
      · have hd : d ≠ 0 := fun hd => hb ((h rfl).mpr hd)
        exact ⟨e.symm ((translationParametersEquiv hb hd).symm 0)⟩
    · exact ⟨e.symm ((parametersEquivSlopes ha).symm ⟨(1,a),one_mul a⟩)⟩

/-- Count actual ordered decompositions, including the incompatible cases. -/
theorem card_fiber [Finite K] [DecidableEq K] (a b a' d : K) :
    Nat.card (Fiber (affine a b) (affine a' d)) =
      if a' ≠ a then 0
      else if a=1 then
        if b=0 then if d=0 then Nat.card K * (Nat.card K-1) else 0
        else if d=0 then 0 else Nat.card K
      else if a=0 then 2 * Nat.card K - 1 else Nat.card K - 1 := by
  classical
  have card_empty (h : ¬ Nonempty (Fiber (affine a b) (affine a' d))) :
      Nat.card (Fiber (affine a b) (affine a' d)) = 0 :=
    Nat.card_eq_zero.mpr (Or.inl ⟨fun x => h ⟨x⟩⟩)
  by_cases h' : a'=a
  · subst a'
    simp only [ne_eq,not_true_eq_false,ite_false]
    let e := fiberEquivParameters a b a d
    by_cases ha : a=1
    · subst a
      simp only [ite_true]
      by_cases hb : b=0 <;> by_cases hd : d=0
      · subst b
        subst d
        simp only [ite_true]
        rw [Nat.card_congr (e.trans identityParametersEquiv),Nat.card_prod,Nat.card_units,mul_comm]
      · simpa [hb,hd] using card_empty (fun hf => hd (((fiber_nonempty_iff _ _ _ _).mp hf).2 rfl |>.mp hb))
      · simpa [hb,hd] using card_empty (fun hf => hb (((fiber_nonempty_iff _ _ _ _).mp hf).2 rfl |>.mpr hd))
      · simpa [hb,hd] using Nat.card_congr (e.trans (translationParametersEquiv hb hd))
    · simp only [ha,ite_false]
      let e' := e.trans (parametersEquivSlopes ha)
      by_cases hz : a=0
      · subst a
        simp only [ite_true]
        rw [Nat.card_congr (e'.trans slopesZeroEquivSum), Nat.card_sum, Nat.card_units]
        have hn : 0 < Nat.card K := Nat.card_pos
        omega
      · simpa [hz, Nat.card_units] using Nat.card_congr (e'.trans (slopesEquivUnits hz))
  · simpa [h'] using card_empty (fun hf => h' ((fiber_nonempty_iff _ _ _ _).mp hf).1)

end D5.S3.Algebra.FiniteRings.AffineOppositeComposition
