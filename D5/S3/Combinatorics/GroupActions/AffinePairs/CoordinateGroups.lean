/- GID: D5/S3/Combinatorics/GroupActions/AffinePairs/CoordinateGroups
   generality: G
   mirror-B: D5/B/S3/Combinatorics/GroupActions/AffinePairs/CoordinateGroups
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Pair orbits and generators of affine groups with diagonal or monomial linear part. -/

import D5.S3.Combinatorics.GroupActions.AffinePairs.DifferenceOrbits
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.GroupWithZero.Action.Pi
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.InformationTheory.Hamming
import Mathlib.Logic.Equiv.Fintype

/-!
# Diagonal and monomial linear parts

Let `K` be a field with `q` elements and let `n` be the number of coordinates. This module describes
the orbits on pairs of points for two affine groups. Their linear parts consist of diagonal matrices
and of monomial matrices.

* `diagonal_pairs`: orbits are classified by the set of coordinates where the two points agree.
* `monomial_pairs`: orbits are classified by the Hamming distance.
* `closure_homotheties`: the homotheties of ratio `c ≠ 1` about all centres generate the affine
  group whose linear part consists of the powers of `c`. This holds over every division ring.
* `closure_homotheties_coordinates`: if `c` generates the nonzero scalars, coordinate scalings and
  coordinate permutations extend this group to the two groups above.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.GroupActions.AffinePairs.CoordinateGroups

open MulAction
open DifferenceOrbits

private theorem card_affineGroup {H V : Type*} [Group H] [AddGroup V] [DistribMulAction H V]
    [FaithfulSMul H V] : Nat.card (affineGroup H V) = Nat.card H * Nat.card V := by
  have h := (affineGroup_counts H V).1
  rwa [(MonoidHom.ker_eq_bot_iff _).2 (toPerm_injective (α := H) (β := V)),
    Subgroup.card_bot, mul_one] at h

/-! ### Diagonal matrices -/

section Diagonal

variable {K ι : Type*} [DivisionRing K]

private theorem mem_orbit_diagonal {d d' : ι → K} :
    d' ∈ orbit (ι → Kˣ) d ↔ ∀ i, d' i = 0 ↔ d i = 0 := by
  classical
  constructor
  · rintro ⟨c, rfl⟩ i
    exact (c i).mul_right_eq_zero
  · intro h
    refine ⟨fun i => if hi : d i = 0 then 1 else
      Units.mk0 (d' i * (d i)⁻¹) (mul_ne_zero (mt (h i).1 hi) (inv_ne_zero hi)), funext fun i => ?_⟩
    change ((if hi : d i = 0 then 1 else _ : Kˣ) : K) * d i = d' i
    split_ifs with hi
    · rw [hi, mul_zero, (h i).2 hi]
    · exact inv_mul_cancel_right₀ hi _

private instance [Nonempty ι] : FaithfulSMul (ι → Kˣ) (ι → K) :=
  ⟨fun {c c'} h => funext fun i => Units.ext <| by
    simpa [Units.smul_def] using congrFun (h 1) i⟩

private theorem card_unit_functions (s : Finset ι) :
    Nat.card (s → Kˣ) = (Nat.card K - 1) ^ s.card := by
  rw [Nat.card_fun, Nat.card_units, Nat.card_eq_fintype_card (α := s), Fintype.card_coe]

variable [Fintype ι]

variable [DecidableEq K]

/-- The vectors with a given support correspond to the functions from the support to `Kˣ`. -/
private noncomputable def supportEquiv [DecidableEq ι] (s : Finset ι) :
    {d : ι → K // (Finset.univ.filter fun i => d i ≠ 0) = s} ≃ (s → Kˣ) where
  toFun d i := Units.mk0 (d.1 i) (Finset.mem_filter.1 ((Finset.ext_iff.1 d.2 i).2 i.2)).2
  invFun c := ⟨fun i => if hi : i ∈ s then (c ⟨i, hi⟩ : K) else 0, by
    ext i
    by_cases hi : i ∈ s <;> simp [hi]⟩
  left_inv d := by
    refine Subtype.ext (funext fun i => ?_)
    by_cases hi : i ∈ s
    · simp [hi]
    · have : d.1 i = 0 := by
        by_contra h
        exact hi (d.2 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
      simp [hi, this]
  right_inv c := by
    funext i
    exact Units.ext (by simp)

private theorem card_support_eq (s : Finset ι) :
    Nat.card {d : ι → K // (Finset.univ.filter fun i => d i ≠ 0) = s} =
      (Nat.card K - 1) ^ s.card := by
  classical
  rw [Nat.card_congr (supportEquiv s), card_unit_functions]

private theorem support_eq_iff (d d' : ι → K) :
    (Finset.univ.filter fun i => d' i ≠ 0) = (Finset.univ.filter fun i => d i ≠ 0) ↔
      ∀ i, d' i = 0 ↔ d i = 0 := by
  simp [Finset.ext_iff, not_iff_not]

private theorem card_quotient_of_invariant {G X β : Type*} [Group G] [MulAction G X]
    (f : X → β) (hf : ∀ x x', x' ∈ orbit G x ↔ f x' = f x) (hs : Function.Surjective f) :
    Nat.card (orbitRel.Quotient G X) = Nat.card β := by
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift f fun a b h => (hf b a).1 h) ⟨?_, ?_⟩)
  · rintro ⟨a⟩ ⟨b⟩ h
    exact Quotient.sound ((hf b a).2 h)
  · exact fun b => (hs b).imp' (Quotient.mk _) fun _ h => h

/-- Let `K` have `q` elements and let `ι` have `n` elements. Consider the group of the maps
`w ↦ (c i * w i + t i)` with nonzero scalars `c i`. Two pairs lie in one orbit iff they agree in the
same coordinates. The orbit of `(x, y)` has `q ^ n * (q - 1) ^ m` elements, where `m` is the Hamming
distance of `x` and `y`. There are `2 ^ n` orbits, and the group has `(q - 1) ^ n * q ^ n` elements.
For infinite `K` read `q = 0`. -/
theorem diagonal_pairs :
    (∀ x y : ι → K, orbit (affineGroup (ι → Kˣ) (ι → K)) (x, y) =
      {p | ∀ i, p.1 i = p.2 i ↔ x i = y i}) ∧
    (∀ x y : ι → K, Nat.card (orbit (affineGroup (ι → Kˣ) (ι → K)) (x, y)) =
      Nat.card K ^ Fintype.card ι * (Nat.card K - 1) ^ hammingDist x y) ∧
    Nat.card (orbitRel.Quotient (affineGroup (ι → Kˣ) (ι → K)) ((ι → K) × (ι → K))) =
      2 ^ Fintype.card ι ∧
    Nat.card (affineGroup (ι → Kˣ) (ι → K)) =
      (Nat.card K - 1) ^ Fintype.card ι * Nat.card K ^ Fintype.card ι := by
  classical
  obtain ⟨-, horbit, hquot⟩ := affineGroup_counts (ι → Kˣ) (ι → K)
  have hV : Nat.card (ι → K) = Nat.card K ^ Fintype.card ι := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ι)]
  refine ⟨fun x y => Set.ext fun p => ?_, fun x y => ?_, ?_, ?_⟩
  · rw [← Prod.mk.eta (p := p), mem_orbit_pair_iff, mem_orbit_diagonal]
    simp only [Pi.sub_apply, sub_eq_zero, Set.mem_ofPred_eq]
  · rw [horbit, hV]
    congr 1
    have : orbit (ι → Kˣ) (x - y) = {d : ι → K | (Finset.univ.filter fun i => d i ≠ 0) =
        Finset.univ.filter fun i => (x - y) i ≠ 0} := by
      ext d
      rw [mem_orbit_diagonal, Set.mem_ofPred_eq, support_eq_iff]
    rw [this]
    refine (card_support_eq _).trans ?_
    simp only [hammingDist, Pi.sub_apply, ne_eq, sub_eq_zero]
  · rw [hquot, card_quotient_of_invariant
      (fun d : ι → K => Finset.univ.filter fun i => d i ≠ 0)
      (fun d d' => by rw [mem_orbit_diagonal, support_eq_iff])
      (fun s => ⟨fun i => if i ∈ s then 1 else 0, by ext i; simp⟩),
      Nat.card_eq_fintype_card, Fintype.card_finset]
  · rcases isEmpty_or_nonempty ι with h | h
    · rw [Fintype.card_eq_zero, pow_zero, pow_zero, mul_one]
      have : Subsingleton (affineGroup (ι → Kˣ) (ι → K)) :=
        ⟨fun g g' => Subtype.ext (Equiv.ext fun w => Subsingleton.elim _ _)⟩
      rw [Nat.card_unique]
    · rw [card_affineGroup, hV, Nat.card_fun, Nat.card_units,
        Nat.card_eq_fintype_card (α := ι)]

end Diagonal

/-! ### Monomial matrices -/

section Monomial

variable (K ι : Type*) [Field K]

/-- The group of the linear maps `w ↦ (c i * w (σ i))` with nonzero scalars `c i` and a permutation
`σ` of the coordinates. -/
def monomialGroup : Subgroup ((ι → K) ≃ₗ[K] (ι → K)) where
  carrier := {g | ∃ (c : ι → Kˣ) (σ : Equiv.Perm ι), ∀ w i, g w i = c i * w (σ i)}
  one_mem' := ⟨1, 1, fun w i => by simp⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨c₁, σ₁, e₁⟩ ⟨c₂, σ₂, e₂⟩
    exact ⟨fun i => c₁ i * c₂ (σ₁ i), σ₂ * σ₁, fun w i => by
      rw [LinearEquiv.mul_apply, e₁, e₂, Units.val_mul, mul_assoc]; rfl⟩
  inv_mem' := by
    rintro g ⟨c, σ, e⟩
    refine ⟨fun i => (c (σ⁻¹ i))⁻¹, σ⁻¹, fun w i => ?_⟩
    have h := e (g⁻¹ w) (σ⁻¹ i)
    rw [show g (g⁻¹ w) = w from g.apply_symm_apply w,
      show σ (σ⁻¹ i) = i from σ.apply_symm_apply i] at h
    rw [h, Units.inv_mul_cancel_left]

variable {K ι}

/-- The monomial map with coefficients `c` and permutation `σ`. -/
private def monomialMap (c : ι → Kˣ) (σ : Equiv.Perm ι) : monomialGroup K ι :=
  ⟨{ toFun := fun w i => c i * w (σ i)
     map_add' := fun w w' => funext fun i => mul_add _ _ _
     map_smul' := fun a w => funext fun i => mul_left_comm _ _ _
     invFun := fun w i => ((c (σ⁻¹ i))⁻¹ : Kˣ) * w (σ⁻¹ i)
     left_inv := fun w => funext fun i => by simp
     right_inv := fun w => funext fun i => by simp }, c, σ, fun _ _ => rfl⟩

private theorem monomialMap_smul (c : ι → Kˣ) (σ : Equiv.Perm ι) (w : ι → K) (i : ι) :
    (monomialMap c σ • w) i = c i * w (σ i) := rfl

private theorem monomialMap_bijective :
    Function.Bijective fun q : (ι → Kˣ) × Equiv.Perm ι => monomialMap (K := K) q.1 q.2 := by
  classical
  constructor
  · rintro ⟨c, σ⟩ ⟨c', σ'⟩ h
    have e : ∀ (w : ι → K) i, c i * w (σ i) = c' i * w (σ' i) := fun w i =>
      congrFun (congrArg (fun g : monomialGroup K ι => g • w) h) i
    have hc : c = c' := funext fun i => Units.ext <| by simpa using e 1 i
    subst hc
    refine Prod.ext rfl (Equiv.ext fun i => ?_)
    by_contra hne
    have := e (Pi.single (σ i) 1) i
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne), mul_zero, mul_one] at this
    exact (c i).ne_zero this
  · rintro ⟨g, c, σ, e⟩
    exact ⟨(c, σ), Subtype.ext (LinearEquiv.ext fun w => funext fun i => (e w i).symm)⟩

variable [Fintype ι] [DecidableEq K]

private theorem mem_orbit_monomial {d d' : ι → K} :
    d' ∈ orbit (monomialGroup K ι) d ↔ hammingNorm d' = hammingNorm d := by
  classical
  constructor
  · rintro ⟨⟨g, c, σ, e⟩, rfl⟩
    refine Finset.card_bij (fun i _ => σ i) (fun i hi => ?_) (fun i _ j _ h => σ.injective h)
      fun j hj => ⟨σ⁻¹ j, ?_, by simp⟩
    · have hi' : g d i ≠ 0 := (Finset.mem_filter.1 hi).2
      rw [e] at hi'
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, right_ne_zero_of_mul hi'⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      change g d _ ≠ 0
      rw [e]
      simpa using hj
  · intro h
    have hc : Fintype.card {i // d' i ≠ 0} = Fintype.card {i // d i ≠ 0} := by
      simpa only [Fintype.card_subtype, hammingNorm] using h
    let σ : Equiv.Perm ι := (Fintype.equivOfCardEq hc).extendSubtype
    have hσ : ∀ i, d' i = 0 ↔ (d ∘ σ) i = 0 := fun i => by
      by_cases hi : d' i = 0
      · have := (Fintype.equivOfCardEq hc).extendSubtype_not_mem i (not_not.2 hi)
        exact iff_of_true hi (not_not.1 this)
      · have := (Fintype.equivOfCardEq hc).extendSubtype_mem i hi
        exact iff_of_false hi this
    obtain ⟨c, hc'⟩ := mem_orbit_diagonal.2 hσ
    exact ⟨monomialMap c σ, hc'⟩

private theorem card_hammingNorm_eq (m : ℕ) :
    Nat.card {d : ι → K // hammingNorm d = m} =
      (Fintype.card ι).choose m * (Nat.card K - 1) ^ m := by
  classical
  have e : {d : ι → K // hammingNorm d = m} ≃
      Σ s : Finset.powersetCard m (Finset.univ : Finset ι),
        {d : ι → K // (Finset.univ.filter fun i => d i ≠ 0) = s} :=
    { toFun := fun d => ⟨⟨Finset.univ.filter fun i => d.1 i ≠ 0,
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, d.2⟩⟩, d.1, rfl⟩
      invFun := fun q => ⟨q.2.1, by
        rw [hammingNorm, q.2.2]; exact (Finset.mem_powersetCard.1 q.1.2).2⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨s, hs⟩, d, h⟩
        change (Finset.univ.filter fun i => d i ≠ 0) = s at h
        subst h
        rfl }
  have f : ∀ s : Finset.powersetCard m (Finset.univ : Finset ι),
      {d : ι → K // (Finset.univ.filter fun i => d i ≠ 0) = s} ≃ (Fin m → Kˣ) := fun s =>
    (supportEquiv s.1).trans
      (Equiv.arrowCongr (s.1.equivFinOfCardEq (Finset.mem_powersetCard.1 s.2).2) (Equiv.refl _))
  rw [Nat.card_congr (e.trans ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaEquivProd _ _))),
    Nat.card_prod, Nat.card_fun, Nat.card_units, Nat.card_fin,
    Nat.card_eq_fintype_card (α := Finset.powersetCard m (Finset.univ : Finset ι)),
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

private theorem hammingDist_eq_norm_sub (x y : ι → K) :
    hammingDist x y = hammingNorm (x - y) := by
  simp only [hammingDist, hammingNorm, Pi.sub_apply, ne_eq, sub_eq_zero]

/-- Let `K` have `q` elements and let `ι` have `n` elements. Consider the group of the maps
`w ↦ g w + t` with a monomial map `g`. Two pairs lie in one orbit iff they have the same Hamming
distance. The orbit of pairs at distance `m` has `q ^ n * (n.choose m * (q - 1) ^ m)` elements.
There are `n + 1` orbits, and the group has `(q - 1) ^ n * n! * q ^ n` elements. For infinite `K`
read `q = 0`. -/
theorem monomial_pairs :
    (∀ x y : ι → K, orbit (affineGroup (monomialGroup K ι) (ι → K)) (x, y) =
      {p | hammingDist p.1 p.2 = hammingDist x y}) ∧
    (∀ x y : ι → K, Nat.card (orbit (affineGroup (monomialGroup K ι) (ι → K)) (x, y)) =
      Nat.card K ^ Fintype.card ι * ((Fintype.card ι).choose (hammingDist x y) *
        (Nat.card K - 1) ^ hammingDist x y)) ∧
    Nat.card (orbitRel.Quotient (affineGroup (monomialGroup K ι) (ι → K))
      ((ι → K) × (ι → K))) = Fintype.card ι + 1 ∧
    Nat.card (affineGroup (monomialGroup K ι) (ι → K)) =
      (Nat.card K - 1) ^ Fintype.card ι * (Fintype.card ι).factorial *
        Nat.card K ^ Fintype.card ι := by
  classical
  obtain ⟨-, horbit, hquot⟩ := affineGroup_counts (monomialGroup K ι) (ι → K)
  have hV : Nat.card (ι → K) = Nat.card K ^ Fintype.card ι := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ι)]
  refine ⟨fun x y => Set.ext fun p => ?_, fun x y => ?_, ?_, ?_⟩
  · rw [← Prod.mk.eta (p := p), mem_orbit_pair_iff, mem_orbit_monomial, Set.mem_ofPred_eq,
      hammingDist_eq_norm_sub, hammingDist_eq_norm_sub]
  · rw [horbit, hV, hammingDist_eq_norm_sub, ← card_hammingNorm_eq]
    exact congrArg _ (Nat.card_congr (Equiv.subtypeEquivRight fun d => mem_orbit_monomial))
  · rw [hquot, card_quotient_of_invariant
      (fun d : ι → K => (⟨hammingNorm d, Nat.lt_succ_of_le hammingNorm_le_card_fintype⟩ :
        Fin (Fintype.card ι + 1)))
      (fun d d' => by rw [mem_orbit_monomial, Fin.mk.injEq]) fun m => ?_, Nat.card_fin]
    obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset ι)) (n := m.1) (Nat.lt_succ_iff.1 m.2)
    refine ⟨fun i => if i ∈ s then 1 else 0, Fin.ext ?_⟩
    simp [hammingNorm, hs]
  · have hfaith : FaithfulSMul (monomialGroup K ι) (ι → K) :=
      ⟨fun {g g'} h => Subtype.ext (LinearEquiv.ext h)⟩
    rw [card_affineGroup, hV, ← Nat.card_congr (Equiv.ofBijective _ monomialMap_bijective),
      Nat.card_prod, Nat.card_fun, Nat.card_units, Nat.card_perm, Nat.card_eq_fintype_card (α := ι)]

end Monomial

/-! ### Generators -/

section Generators

/-- If every element of `V` has the form `-(c • a) + a` and if `c` and `S` generate `H`, the maps in
`mem_closure_recentred` generate the affine group of `H`. -/
private theorem closure_recentred_eq {H V : Type*} [Group H] [AddGroup V] [DistribMulAction H V]
    (c : H) (hc : Function.Surjective fun a : V => -(c • a) + a) (S : Set H)
    (hS : Subgroup.closure (insert c S) = ⊤) :
    Subgroup.closure ({g : Equiv.Perm V | ∃ a, ∀ w, g w = c • (w - a) + a} ∪
      {g : Equiv.Perm V | ∃ s ∈ S, ∀ w, g w = s • w}) = affineGroup H V := by
  ext g
  rw [mem_closure_recentred, hS]
  constructor
  · rintro ⟨h, -, t, -, e⟩
    exact ⟨h, t, e⟩
  · rintro ⟨h, t, e⟩
    obtain ⟨a, ha⟩ := hc t
    exact ⟨h, Subgroup.mem_top h, t, AddSubgroup.subset_closure
      ⟨1, Subgroup.mem_top 1, a, ((one_smul _ _).trans ha).symm⟩, e⟩

/-- Every translation vector `t` is `-(c • a) + a` for `a = (1 - c)⁻¹ * t`. -/
private theorem surjective_recentring {K ι : Type*} [DivisionRing K] {c : Kˣ} (hc : c ≠ 1) :
    Function.Surjective fun a : ι → K => -(c • a) + a := fun t =>
  ⟨fun i => (1 - c : K)⁻¹ * t i, funext fun i => by
    have h : (1 - c : K) * ((1 - c : K)⁻¹ * t i) = t i :=
      mul_inv_cancel_left₀ (sub_ne_zero.2 fun h => hc (Units.ext h.symm)) _
    rwa [sub_mul, one_mul, sub_eq_neg_add] at h⟩

/-- Let `K` be a division ring and `c` a scalar with `c ≠ 0` and `c ≠ 1`. The homotheties
`w ↦ c • (w - a) + a` about all centres `a` generate the group of the maps `w ↦ u • w + t`, where
`u` is a power of `c` with an exponent in `ℤ` and `t` is an arbitrary vector. -/
theorem closure_homotheties {K ι : Type*} [DivisionRing K] (c : Kˣ) (hc : c ≠ 1) :
    Subgroup.closure {g : Equiv.Perm (ι → K) | ∃ a, ∀ w, g w = c • (w - a) + a} =
      affineGroup (Subgroup.zpowers c) (ι → K) := by
  have h := closure_recentred_eq (H := Subgroup.zpowers c) (V := ι → K)
    ⟨c, Subgroup.mem_zpowers c⟩ (surjective_recentring hc) ∅ (by
      rw [insert_empty_eq, ← Subgroup.zpowers_eq_closure, Subgroup.eq_top_iff']
      rintro ⟨_, k, rfl⟩
      exact ⟨k, Subtype.ext (Subgroup.coe_zpow _ _ _)⟩)
  simpa only [Set.mem_empty_iff_false, false_and, exists_false, Set.ofPred_false, Set.union_empty,
    Subgroup.mk_smul] using h

variable {K ι : Type*} [Field K] [Finite ι] [DecidableEq ι]

private theorem closure_mulSingle (c : Kˣ) (hc : Subgroup.zpowers c = ⊤) :
    Subgroup.closure (Set.range fun i : ι => (Pi.mulSingle i c : ι → Kˣ)) = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun x => Subgroup.pi_mem_of_mulSingle_mem x fun i => ?_
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hc ▸ Subgroup.mem_top (x i))
  rw [← hk, Pi.mulSingle_zpow]
  exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self i)) k

/-- Let the scalar `c ≠ 1` generate the group of nonzero scalars. Then the field is finite. The
homotheties `w ↦ c • (w - a) + a` about all centres `a` and the maps that multiply one coordinate by
`c` generate the group of the maps `w ↦ (u i * w i + t i)` with scalars `u i ≠ 0`. If the
permutations of the coordinates are added, they generate the group of the maps `w ↦ g w + t` with a
monomial map `g`. -/
theorem closure_homotheties_coordinates (c : Kˣ) (hc1 : c ≠ 1) (hc : Subgroup.zpowers c = ⊤) :
    Subgroup.closure ({g : Equiv.Perm (ι → K) | ∃ a, ∀ w, g w = c • (w - a) + a} ∪
        {g | ∃ i, ∀ w, g w = Function.update w i (c * w i)}) = affineGroup (ι → Kˣ) (ι → K) ∧
    Subgroup.closure ({g : Equiv.Perm (ι → K) | ∃ a, ∀ w, g w = c • (w - a) + a} ∪
        ({g | ∃ i, ∀ w, g w = Function.update w i (c * w i)} ∪
          {g | ∃ σ : Equiv.Perm ι, ∀ w, g w = w ∘ σ})) =
      affineGroup (monomialGroup K ι) (ι → K) := by
  have hsurj := surjective_recentring (ι := ι) hc1
  have hupd : ∀ (i : ι) (w : ι → K),
      Function.update w i (c * w i) = (Pi.mulSingle i c : ι → Kˣ) • w := fun i w =>
    funext fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simp [Units.smul_def]
      · simp [hj]
  have hdiag := closure_mulSingle (ι := ι) c hc
  refine ⟨?_, ?_⟩
  · have h := closure_recentred_eq (H := ι → Kˣ) (V := ι → K) (fun _ => c) hsurj
      (Set.range fun i : ι => (Pi.mulSingle i c : ι → Kˣ))
      (top_le_iff.1 (hdiag ▸ Subgroup.closure_mono (Set.subset_insert _ _)))
    rw [← h]
    congr 2
    ext g
    simp only [Set.mem_ofPred_eq, Set.exists_range_iff, hupd]
  · let D : (ι → Kˣ) →* monomialGroup K ι :=
      { toFun := fun u => monomialMap u 1
        map_one' := Subtype.ext (LinearEquiv.ext fun w => funext fun i => one_mul _)
        map_mul' := fun u v => Subtype.ext (LinearEquiv.ext fun w => funext fun i =>
          mul_assoc _ _ _) }
    let S : Set (monomialGroup K ι) := (Set.range fun i : ι => D (Pi.mulSingle i c)) ∪
      Set.range fun σ : Equiv.Perm ι => monomialMap 1 σ
    have hS : Subgroup.closure (insert (D fun _ => c) S) = ⊤ := by
      refine (Subgroup.eq_top_iff' _).2 fun g => ?_
      obtain ⟨⟨u, σ⟩, rfl⟩ := monomialMap_bijective.2 g
      have h1 : D u ∈ Subgroup.closure (insert (D fun _ => c) S) := by
        have : u ∈ (Subgroup.closure (insert (D fun _ => c) S)).comap D := by
          refine (Subgroup.closure_le _).2 ?_ (hdiag ▸ Subgroup.mem_top u)
          rintro _ ⟨i, rfl⟩
          exact Subgroup.subset_closure (Or.inr (Or.inl ⟨i, rfl⟩))
        exact this
      have h2 : monomialMap 1 σ ∈ Subgroup.closure (insert (D fun _ => c) S) :=
        Subgroup.subset_closure (Or.inr (Or.inr ⟨σ, rfl⟩))
      convert Subgroup.mul_mem _ h1 h2 using 1
      refine Subtype.ext (LinearEquiv.ext fun w => funext fun i => ?_)
      change (u i : K) * w (σ i) = u i * (((1 : ι → Kˣ) i : Kˣ) * w (σ i))
      rw [Pi.one_apply, Units.val_one, one_mul]
    have h := closure_recentred_eq (H := monomialGroup K ι) (V := ι → K)
      (D fun _ => c) hsurj S hS
    rw [← h]
    congr 2
    ext g
    simp only [Set.mem_union, Set.mem_ofPred_eq, S, or_and_right, exists_or,
      Set.exists_range_iff, hupd]
    refine or_congr Iff.rfl (exists_congr fun σ => forall_congr' fun w => ?_)
    have : monomialMap (1 : ι → Kˣ) σ • w = w ∘ σ := funext fun i => by
      rw [monomialMap_smul, Pi.one_apply, Units.val_one, one_mul]; rfl
    rw [this]

end Generators

end D5.S3.Combinatorics.GroupActions.AffinePairs.CoordinateGroups
