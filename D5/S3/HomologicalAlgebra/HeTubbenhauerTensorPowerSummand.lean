/- GID: D5/S3/HomologicalAlgebra/HeTubbenhauerTensorPowerSummand
   generality: G
   mirror-B: D5/B/S3/HomologicalAlgebra/HeTubbenhauerTensorPowerSummand
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: A tensor power of a finite monoid representation contains a nonzero summand induced from its units when only the identity acts as identity. -/

/- admission_basis: open-problem-resolution (#44291; candidate Proved) -/

import D5.S3.HomologicalAlgebra.TensorNullSummand
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Dual
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Artinian.Module

/-!
# He–Tubbenhauer, Conjecture 3A.2

A tensor power of a finite-dimensional unital representation of a finite monoid
contains a nonzero invariant direct summand of the form Ind(W) when only the
identity acts as the identity. Here Ind(W) extends a representation of the unit
group by zero on nonunits, as in [arXiv:2508.04054v1, §3A](https://arxiv.org/abs/2508.04054v1).

A normalized tensor and covector annihilate the nonunit actions on opposite
sides. Unit-group interpolation yields a split regular representation in a
finite sum of tensor powers. Fitting decomposition extracts the desired
summand in one power, keeping one component per interpolation subset.
-/

namespace D5.S3.HomologicalAlgebra.HeTubbenhauerTensorPowerSummand

open scoped BigOperators DirectSum TensorProduct

open TensorNullSummand (tensorAction)

universe u v w

section TensorAnnihilation

variable {k M V : Type*} [Field k] [Monoid M] [AddCommGroup V] [Module k V]

private theorem nonunit_acts_singularly [Finite M] (ρ : M →* Module.End k V)
    (reflects_one : ∀ m : M, ρ m = 1 → m = 1) (m : M) (hm : ¬ IsUnit m) :
    ¬ IsUnit (ρ m) := by
  intro hunit
  obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => m ^ n)
  wlog hij : i < j generalizing i j
  · exact this j i hne.symm heq.symm (by omega)
  have hpow : (ρ m) ^ i = (ρ m) ^ j := by
    simpa only [map_pow] using congrArg (fun x => ρ x) heq
  have hcancel : (ρ m) ^ i * (ρ m) ^ (j - i) = (ρ m) ^ i * 1 := by
    rw [← pow_add, Nat.add_sub_of_le hij.le, mul_one]
    exact hpow.symm
  have hone : (ρ m) ^ (j - i) = 1 := (hunit.pow i).mul_right_inj.mp hcancel
  have hmPower : m ^ (j - i) = 1 := reflects_one _ (by simpa only [map_pow] using hone)
  have hunitPower : IsUnit (m ^ (j - i)) := hmPower.symm ▸ isUnit_one
  exact hm ((isUnit_pow_iff (Nat.sub_ne_zero_of_lt hij)).mp hunitPower)

private theorem kernel_pair [FiniteDimensional k V] (f : Module.End k V)
    (hf : ¬ IsUnit f) : ∃ v : V, ∃ φ : Module.Dual k V, f v = 0 ∧ φ v = 1 := by
  have hker : LinearMap.ker f ≠ ⊥ := fun h => hf ((LinearMap.isUnit_iff_ker_eq_bot f).2 h)
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hker
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hv0
  exact ⟨v, φ, LinearMap.mem_ker.1 hv, hφ⟩

private theorem image_pair [FiniteDimensional k V] (f : Module.End k V)
    (hf : ¬ IsUnit f) : ∃ v : V, ∃ φ : Module.Dual k V, φ v = 1 ∧ ∀ x, φ (f x) = 0 := by
  have hrange : LinearMap.range f ≠ ⊤ := fun h => hf ((LinearMap.isUnit_iff_range_eq_top f).2 h)
  obtain ⟨v, hv⟩ : ∃ v : V, v ∉ LinearMap.range f :=
    not_forall.mp (fun h => hrange (Submodule.eq_top_iff'.2 h))
  have hq : (LinearMap.range f).mkQ v ≠ 0 := by
    intro hzero
    rw [Submodule.mkQ_apply] at hzero
    exact hv ((Submodule.Quotient.mk_eq_zero (x := v) (LinearMap.range f)).mp hzero)
  obtain ⟨η, hη⟩ := Module.Projective.exists_dual_eq_one k hq
  refine ⟨v, η.comp (LinearMap.range f).mkQ, hη, ?_⟩
  intro x
  have hx : (LinearMap.range f).mkQ (f x) = 0 :=
    LinearMap.congr_fun (LinearMap.range_mkQ_comp f) x
  rw [LinearMap.comp_apply, hx, map_zero]

/-- A normalized pure tensor and product covector in the same positive degree, with
one kernel slot and one image-annihilator slot for each nonunit. The extra normalized
slot gives positive degree also when the monoid is a group. -/
private theorem exists_pure_annihilating_pair [Finite M] [FiniteDimensional k V] [Nontrivial V]
    (ρ : M →* Module.End k V) (reflects_one : ∀ m : M, ρ m = 1 → m = 1) :
    ∃ n : ℕ, 0 < n ∧ ∃ q : TensorPower k n V, ∃ ℓ : Module.Dual k (TensorPower k n V),
      ℓ q = 1 ∧
      (∀ m : M, ¬ IsUnit m → tensorAction ρ.toMulHom n m q = 0) ∧
      (∀ m : M, ¬ IsUnit m → ℓ.comp (tensorAction ρ.toMulHom n m) = 0) := by
  classical
  let Nonunit := {m : M // ¬ IsUnit m}
  let : Fintype Nonunit := Fintype.ofFinite Nonunit
  have hsingular (s : Nonunit) : ¬ IsUnit (ρ s.val) :=
    nonunit_acts_singularly ρ reflects_one s.val s.property
  choose vKernel φKernel hvKernel hφKernel using
    (fun s : Nonunit => kernel_pair (ρ s.val) (hsingular s))
  choose vImage φImage hφImage hvanishes using
    (fun s : Nonunit => image_pair (ρ s.val) (hsingular s))
  obtain ⟨vBase, hvBase⟩ := exists_ne (0 : V)
  obtain ⟨φBase, hφBase⟩ := Module.Projective.exists_dual_eq_one k hvBase
  let slots : Option (Nonunit × Bool) → V × Module.Dual k V
    | none => (vBase, φBase)
    | some (s, false) => (vKernel s, φKernel s)
    | some (s, true) => (vImage s, φImage s)
  have hslot (i : Option (Nonunit × Bool)) : (slots i).2 (slots i).1 = 1 := by
    rcases i with _ | ⟨s, b⟩
    · exact hφBase
    · cases b
      · exact hφKernel s
      · exact hφImage s
  let n := Fintype.card (Option (Nonunit × Bool))
  let e : Option (Nonunit × Bool) ≃ Fin n := Fintype.equivFin _
  let vectors (i : Fin n) : V := (slots (e.symm i)).1
  let covectors (i : Fin n) : Module.Dual k V := (slots (e.symm i)).2
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨none⟩
  refine ⟨n, hn, PiTensorProduct.tprod k vectors,
    PiTensorProduct.dualDistrib (PiTensorProduct.tprod k covectors), ?_, ?_, ?_⟩
  · rw [PiTensorProduct.dualDistrib_apply]
    exact Finset.prod_eq_one (fun i _ => hslot (e.symm i))
  · intro m hm
    let s : Nonunit := ⟨m, hm⟩
    change PiTensorProduct.map (fun _ : Fin n => ρ m) (PiTensorProduct.tprod k vectors) = 0
    rw [PiTensorProduct.map_tprod]
    apply (PiTensorProduct.tprod k).map_coord_zero
      (m := fun i : Fin n => ρ m (vectors i)) (e (some (s, false)))
    simpa only [vectors, slots, Equiv.symm_apply_apply] using hvKernel s
  · intro m hm
    let s : Nonunit := ⟨m, hm⟩
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    change PiTensorProduct.dualDistrib (PiTensorProduct.tprod k covectors)
      (PiTensorProduct.map (fun _ : Fin n => ρ m) (PiTensorProduct.tprod k x)) = 0
    rw [PiTensorProduct.map_tprod, PiTensorProduct.dualDistrib_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ (e (some (s, true)))) ?_
    simpa only [covectors, slots, Equiv.symm_apply_apply] using hvanishes s (x (e (some (s, true))))

end TensorAnnihilation

section UnitInterpolation

noncomputable section

variable {k G M V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- A coefficient distinguishes two distinct actions, with prescribed difference one. -/
private theorem exists_normalized_coefficient {A B : Module.End k V} (hAB : A ≠ B) :
    ∃ (v : V) (φ : Module.Dual k V), φ (A v) - φ (B v) = 1 := by
  classical
  have h : ¬ ∀ v, A v = B v := fun h => hAB (LinearMap.ext h)
  obtain ⟨v, hv⟩ := not_forall.mp h
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k (sub_ne_zero.mpr hv)
  exact ⟨v, φ, by simpa only [map_sub] using hφ⟩

/-- Restriction to units is faithful when the monoid representation reflects the identity. -/
private theorem units_injective [Monoid M] (ρ : Representation k M V)
    (hreflect : ∀ m : M, ρ m = 1 → m = 1) :
    Function.Injective (ρ.comp (Units.coeHom M)) := by
  let σ := ρ.comp (Units.coeHom M)
  change Function.Injective σ
  intro g h hgh
  have hmul : σ (g * h⁻¹) = 1 := by
    calc
      σ (g * h⁻¹) = σ h * σ h⁻¹ := by rw [map_mul, hgh]
      _ = 1 := by rw [← map_mul]; simp
  have hone : g * h⁻¹ = 1 := Units.ext (hreflect _ hmul)
  calc
    g = (g * h⁻¹) * h := by simp [mul_assoc]
    _ = h := by rw [hone, one_mul]

/-- The delta function at `a`. -/
private def delta (k : Type*) [Field k] (a h : G) : k := by
  classical
  exact if h = a then 1 else 0

/-- For each other element, subtract the coefficient's value there. The product is one at
`a` by normalization, and the factor indexed by `h` vanishes at every `h ≠ a`. -/
private theorem exists_delta_product [Monoid G] [Fintype G] [DecidableEq G]
    (ρ : Representation k G V) (hfaith : Function.Injective ρ) (a : G) :
    ∃ (v : {g : G // g ≠ a} → V) (φ : {g : G // g ≠ a} → Module.Dual k V), ∀ h : G,
      (∏ j : {g : G // g ≠ a}, (φ j (ρ h (v j)) - φ j (ρ j.val (v j)))) =
        delta k a h := by
  have hsep (j : {g : G // g ≠ a}) :
      ∃ (v : V) (φ : Module.Dual k V), φ (ρ a v) - φ (ρ j.val v) = 1 :=
    exists_normalized_coefficient (A := ρ a) (B := ρ j.val)
      (fun heq => j.property (hfaith heq).symm)
  let v (j : {g : G // g ≠ a}) : V := (hsep j).choose
  let φ (j : {g : G // g ≠ a}) : Module.Dual k V := (hsep j).choose_spec.choose
  have hnorm (j : {g : G // g ≠ a}) : φ j (ρ a (v j)) - φ j (ρ j.val (v j)) = 1 :=
    (hsep j).choose_spec.choose_spec
  refine ⟨v, φ, fun h => ?_⟩
  by_cases ha : h = a
  · subst h
    simp [delta, hnorm]
  · let j : {g : G // g ≠ a} := ⟨h, ha⟩
    simpa only [delta, if_neg ha] using
      (Finset.prod_eq_zero (f := fun i => φ i (ρ h (v i)) - φ i (ρ i.val (v i)))
        (Finset.mem_univ j) (sub_self (φ j (ρ h (v j)))))

/-- The diagonal action on tensor powers, using the same tensor map as `TensorNullSummand`. -/
private def tensorPowerRep [Monoid G] (ρ : Representation k G V) (n : ℕ) :
    Representation k G (TensorPower k n V) where
  toFun := tensorAction ρ.toMulHom n
  map_one' := by
    change PiTensorProduct.map (fun _ : Fin n => ρ 1) = 1
    simp only [map_one, PiTensorProduct.map_one]
  map_mul' g h := by
    change PiTensorProduct.map (fun _ : Fin n => ρ (g * h)) =
      PiTensorProduct.map (fun _ : Fin n => ρ g) * PiTensorProduct.map (fun _ : Fin n => ρ h)
    simp only [map_mul]
    exact PiTensorProduct.map_mul (fun _ : Fin n => ρ g) (fun _ : Fin n => ρ h)

/-- A product of coefficients is the coefficient of the pure tensor and product covector. -/
private theorem tensorPower_coefficient_tprod [Monoid G] (ρ : Representation k G V) {n : ℕ}
    (v : Fin n → V) (φ : Fin n → Module.Dual k V) (h : G) :
    PiTensorProduct.dualDistrib (PiTensorProduct.tprod k φ)
        (tensorPowerRep ρ n h (PiTensorProduct.tprod k v)) =
      ∏ i, φ i (ρ h (v i)) := by
  change PiTensorProduct.dualDistrib (PiTensorProduct.tprod k φ)
      (PiTensorProduct.map (fun _ : Fin n => ρ h) (PiTensorProduct.tprod k v)) = _
  rw [PiTensorProduct.map_tprod, PiTensorProduct.dualDistrib_apply]

/-- One copy of the tensor power of degree `s.card` for each subset `s` of the factors. -/
private abbrev InterpolationSum (k : Type*) [Field k] (V : Type*) [AddCommGroup V] [Module k V]
    (J : Type*) := ⨁ s : Finset J, TensorPower k s.card V

/-- The expansion of the affine product gives a single coefficient on the finite direct sum. -/
private theorem exists_delta_tensor_coefficient [Monoid G] [Finite G] (ρ : Representation k G V)
    (hfaith : Function.Injective ρ) (a : G) :
    ∃ (x : InterpolationSum k V {g : G // g ≠ a})
      (ℓ : Module.Dual k (InterpolationSum k V {g : G // g ≠ a})), ∀ h : G,
        ℓ ((Representation.directSum
          (fun s : Finset {g : G // g ≠ a} => tensorPowerRep ρ s.card)) h x) = delta k a h := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  obtain ⟨v, φ, hdelta⟩ := exists_delta_product ρ hfaith a
  let J := {g : G // g ≠ a}
  let T (s : Finset J) := TensorPower k s.card V
  let slots (s : Finset J) : s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  let f (j : J) (h : G) : k := φ j (ρ h (v j))
  let c (s : Finset J) : k := ∏ j ∈ sᶜ, -f j j.val
  let x (s : Finset J) : T s := PiTensorProduct.tprod k (fun i => v ((slots s).symm i).val)
  let ψ (s : Finset J) : Module.Dual k (T s) :=
    c s • PiTensorProduct.dualDistrib
      (PiTensorProduct.tprod k (fun i => φ ((slots s).symm i).val))
  refine ⟨∑ s : Finset J, DirectSum.lof k (Finset J) T s (x s),
    DirectSum.toModule k (Finset J) k ψ, ?_⟩
  intro h
  have hterm (s : Finset J) :
      ψ s (tensorPowerRep ρ s.card h (x s)) = (∏ j ∈ s, f j h) * c s := by
    have hreindex : (∏ i : Fin s.card, f ((slots s).symm i).val h) = ∏ j ∈ s, f j h :=
      (Fintype.prod_equiv (slots s).symm (fun i => f ((slots s).symm i).val h)
        (fun j : s => f j.val h) (fun _ => rfl)).trans (Finset.prod_coe_sort s (fun j => f j h))
    change (c s • PiTensorProduct.dualDistrib
      (PiTensorProduct.tprod k (fun i => φ ((slots s).symm i).val)))
      (tensorPowerRep ρ s.card h
        (PiTensorProduct.tprod k (fun i => v ((slots s).symm i).val))) = _
    rw [LinearMap.smul_apply, tensorPower_coefficient_tprod, smul_eq_mul]
    change c s * (∏ i : Fin s.card, f ((slots s).symm i).val h) = _
    rw [hreindex, mul_comm]
  change DirectSum.toModule k (Finset J) k ψ
      (DirectSum.lmap (fun s : Finset J => tensorPowerRep ρ s.card h)
        (∑ s : Finset J, DirectSum.lof k (Finset J) T s (x s))) = _
  calc
    _ = ∑ s : Finset J, ψ s (tensorPowerRep ρ s.card h (x s)) := by
      simp only [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      calc
        _ = DirectSum.toModule k (Finset J) k ψ
            (DirectSum.lof k (Finset J) T s (tensorPowerRep ρ s.card h (x s))) :=
          congrArg (DirectSum.toModule k (Finset J) k ψ)
            (DirectSum.lmap_lof (M := T) (N := T)
              (fun t => tensorPowerRep ρ t.card h) s (x s))
        _ = _ := DirectSum.toModule_lof k (φ := ψ) s _
    _ = ∑ s : Finset J, (∏ j ∈ s, f j h) * c s := Finset.sum_congr rfl fun s _ => hterm s
    _ = ∏ j : J, (f j h + -f j j.val) := (Fintype.prod_add _ _).symm
    _ = delta k a h := by simpa only [sub_eq_add_neg] using hdelta h

/-- At the identity of the unit group, the monoid hypothesis of Conjecture 3A.2 suffices. -/
private theorem exists_unit_delta_tensor_coefficient [Monoid M] [Finite M]
    (ρ : Representation k M V) (hreflect : ∀ m : M, ρ m = 1 → m = 1) :
    ∃ (x : InterpolationSum k V {g : Mˣ // g ≠ 1})
      (ℓ : Module.Dual k (InterpolationSum k V {g : Mˣ // g ≠ 1})), ∀ h : Mˣ,
        ℓ ((Representation.directSum (fun s : Finset {g : Mˣ // g ≠ 1} =>
          tensorPowerRep (ρ.comp (Units.coeHom M)) s.card)) h x) = delta k 1 h := by
  letI : Finite Mˣ := Finite.of_injective (Units.val : Mˣ → M) Units.val_injective
  exact exists_delta_tensor_coefficient _ (units_injective ρ hreflect) 1

end

end UnitInterpolation

section Retraction

noncomputable section

variable {k G M U X W : Type*} [Field k]
variable [AddCommGroup U] [Module k U] [AddCommGroup X] [Module k X]
variable [AddCommGroup W] [Module k W]

private theorem action_mul_apply {S : Type*} [Monoid S]
    (A : Representation k S W) (s t : S) (z : W) :
    A (s * t) z = A s (A t z) := by
  rw [map_mul, Module.End.mul_apply]

private theorem delta_translate [Group G] (h a : G) :
    (fun g => delta k a (h⁻¹ * g)) = delta k (h * a) := by
  classical
  funext g
  simp only [delta]
  exact if_congr (inv_mul_eq_iff_eq_mul : h⁻¹ * g = a ↔ g = h * a) rfl rfl

/-- Extend the prescribed images of the regular basis linearly. -/
private def regularInclusion [Fintype G] (l : G → W) : (G → k) →ₗ[k] W :=
  ∑ g, (LinearMap.proj g : (G → k) →ₗ[k] k).smulRight (l g)

private theorem regularInclusion_apply [Fintype G] (l : G → W) (f : G → k) :
    regularInclusion l f = ∑ g, f g • l g := by
  simp only [regularInclusion, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply]

/-- Record the identity coefficient after translating the input by each inverse. -/
private def regularProjection [Group G] (C : Representation k G W) (ℓ : Module.Dual k W) :
    W →ₗ[k] (G → k) :=
  LinearMap.pi fun g => ℓ.comp (C g⁻¹)

private theorem regularProjection_apply [Group G] (C : Representation k G W)
    (ℓ : Module.Dual k W) (z : W) (g : G) :
    regularProjection C ℓ z g = ℓ (C g⁻¹ z) := rfl

private theorem regularInclusion_translate [Group G] [Fintype G] (C : Representation k G W)
    (l : G → W) (hl : ∀ h g, C h (l g) = l (h * g)) (h : G) (f : G → k) :
    C h (regularInclusion l f) = regularInclusion l (fun g => f (h⁻¹ * g)) := by
  simp only [regularInclusion_apply, map_sum, map_smul, hl]
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun g => ?_)
  change f g • l (h * g) = f (h⁻¹ * (h * g)) • l (h * g)
  simp [← mul_assoc]

private theorem regularProjection_translate [Group G] (C : Representation k G W)
    (ℓ : Module.Dual k W) (h : G) (z : W) :
    regularProjection C ℓ (C h z) = fun g => regularProjection C ℓ z (h⁻¹ * g) := by
  funext g
  simp only [regularProjection_apply, ← action_mul_apply, mul_inv_rev, inv_inv]

private theorem regularProjection_inclusion [Group G] [Fintype G] (C : Representation k G W)
    (l : G → W) (ℓ : Module.Dual k W) (hl : ∀ h g, C h (l g) = l (h * g))
    (hℓ : ∀ g, ℓ (l g) = delta k 1 g) (f : G → k) :
    regularProjection C ℓ (regularInclusion l f) = f := by
  classical
  funext g
  simp only [regularProjection_apply, regularInclusion_apply, map_sum, map_smul, hl, hℓ]
  calc
    _ = ∑ h : G, if h = g then f h else 0 := by
      apply Finset.sum_congr rfl
      intro h _
      have hindex : g⁻¹ * h = 1 ↔ h = g := inv_mul_eq_one.trans eq_comm
      simp only [delta, hindex]
      split_ifs <;> simp
    _ = f g := by simp

/-- The interpolation coefficient splits the regular module using the orbit of `x`. -/
private theorem split_of_delta_coefficient [Group G] [Fintype G] (C : Representation k G X)
    (x : X) (ℓX : Module.Dual k X) (hδ : ∀ g, ℓX (C g x) = delta k 1 g) :
    let j := regularInclusion (k := k) (fun g => C g x)
    let r := regularProjection C ℓX
    (∀ f, r (j f) = f) ∧
      (∀ h f, j (fun g => f (h⁻¹ * g)) = C h (j f)) ∧
      (∀ h z, r (C h z) = fun g => r z (h⁻¹ * g)) := by
  have horbit (h g : G) : C h (C g x) = C (h * g) x :=
    (action_mul_apply C h g x).symm
  exact ⟨regularProjection_inclusion C _ ℓX horbit hδ,
    fun h f => (regularInclusion_translate C _ horbit h f).symm,
    regularProjection_translate C ℓX⟩

variable [Monoid M]

/-- `l_g = (g q) ⊗ jX(δ_g)`. -/
private def tensorRegularVector (A : Representation k M U) (q : U)
    (jX : (Mˣ → k) →ₗ[k] X) (g : Mˣ) : U ⊗[k] X :=
  A (g : M) q ⊗ₜ[k] jX (delta k g)

/-- The product of the annihilating covector and the identity coordinate of `rX`. -/
private def tensorRegularFunctional (φ : Module.Dual k U) (rX : X →ₗ[k] (Mˣ → k)) :
    Module.Dual k (U ⊗[k] X) :=
  let atOne : (Mˣ → k) →ₗ[k] k := LinearMap.proj (1 : Mˣ)
  TensorProduct.lift (φ.smulRight (atOne.comp rX))

private theorem tensorRegularFunctional_tmul (φ : Module.Dual k U)
    (rX : X →ₗ[k] (Mˣ → k)) (u : U) (x : X) :
    tensorRegularFunctional φ rX (u ⊗ₜ[k] x) = φ u * rX x 1 := by
  simp only [tensorRegularFunctional, TensorProduct.lift.tmul, LinearMap.smulRight_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul]

private theorem tensorRegularFunctional_vector (A : Representation k M U) (q : U)
    (φ : Module.Dual k U) (hφ : φ q = 1) (jX : (Mˣ → k) →ₗ[k] X)
    (rX : X →ₗ[k] (Mˣ → k)) (hsplit : ∀ f, rX (jX f) = f) (g : Mˣ) :
    tensorRegularFunctional φ rX (tensorRegularVector A q jX g) = delta k 1 g := by
  classical
  rw [tensorRegularVector, tensorRegularFunctional_tmul, hsplit]
  by_cases hg : g = 1
  · subst g
    simp [delta, hφ]
  · simp [delta, hg, Ne.symm hg]

private theorem tensorRegularFunctional_comp_eq_zero (A : Representation k M U)
    (B : Representation k M X) (φ : Module.Dual k U) (rX : X →ₗ[k] (Mˣ → k))
    (m : M) (hφ : φ.comp (A m) = 0) :
    (tensorRegularFunctional φ rX).comp ((A.tprod B) m) = 0 := by
  apply TensorProduct.ext'
  intro u x
  have hu : φ (A m u) = 0 := LinearMap.congr_fun hφ u
  simp only [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul,
    tensorRegularFunctional_tmul, hu, zero_mul, LinearMap.zero_apply]

/-- Split maps with the inflated regular action, in the function model used by the
Fitting decomposition. -/
private structure SplitRegular (A : Representation k M W) where
  inclusion : (Mˣ → k) →ₗ[k] W
  projection : W →ₗ[k] (Mˣ → k)
  split : ∀ f, projection (inclusion f) = f
  inclusion_units : ∀ (h : Mˣ) f,
    inclusion (fun g => f (h⁻¹ * g)) = A (h : M) (inclusion f)
  projection_units : ∀ (h : Mˣ) z,
    projection (A (h : M) z) = fun g => projection z (h⁻¹ * g)
  inclusion_nonunits : ∀ m, ¬ IsUnit m → ∀ f, A m (inclusion f) = 0
  projection_nonunits : ∀ m, ¬ IsUnit m → ∀ z, projection (A m z) = 0

/-- The annihilating pair and the regular splitting on `X` produce a split inflated
regular module in the diagonal action on `U ⊗ X`. -/
private def tensorSplitRegular [Fintype Mˣ] (A : Representation k M U) (B : Representation k M X)
    (q : U) (φ : Module.Dual k U) (hpair : φ q = 1)
    (hq : ∀ m, ¬ IsUnit m → A m q = 0) (hφ : ∀ m, ¬ IsUnit m → φ.comp (A m) = 0)
    (jX : (Mˣ → k) →ₗ[k] X) (rX : X →ₗ[k] (Mˣ → k))
    (hsplit : ∀ f, rX (jX f) = f)
    (hj : ∀ (h : Mˣ) f, jX (fun g => f (h⁻¹ * g)) = B (h : M) (jX f)) :
    SplitRegular (A.tprod B) := by
  let C := (A.tprod B).comp (Units.coeHom M)
  let l := tensorRegularVector A q jX
  let ℓ := tensorRegularFunctional φ rX
  have hl (h g : Mˣ) : C h (l g) = l (h * g) := by
    change (A.tprod B) (h : M) (tensorRegularVector A q jX g) =
      tensorRegularVector A q jX (h * g)
    simp only [tensorRegularVector, Representation.tprod_apply, TensorProduct.map_tmul]
    rw [← action_mul_apply, ← Units.val_mul, ← hj h, delta_translate]
  have hl₀ (m : M) (hm : ¬ IsUnit m) (g : Mˣ) : (A.tprod B) m (l g) = 0 := by
    simp only [l, tensorRegularVector, Representation.tprod_apply, TensorProduct.map_tmul]
    rw [← action_mul_apply, hq _ (fun hu => hm ((Units.isUnit_mul_units m g).mp hu)),
      TensorProduct.zero_tmul]
  refine {
    inclusion := regularInclusion l
    projection := regularProjection C ℓ
    split := regularProjection_inclusion C l ℓ hl
      (tensorRegularFunctional_vector A q φ hpair jX rX hsplit)
    inclusion_units := fun h f => (regularInclusion_translate C l hl h f).symm
    projection_units := regularProjection_translate C ℓ
    inclusion_nonunits := ?_
    projection_nonunits := ?_ }
  · intro m hm f
    simp only [regularInclusion_apply, map_sum, map_smul, hl₀ m hm, smul_zero,
      Finset.sum_const_zero]
  · intro m hm z
    funext g
    change ℓ ((A.tprod B) (↑(g⁻¹) : M) ((A.tprod B) m z)) = 0
    rw [← action_mul_apply]
    have hm' : ¬ IsUnit ((↑(g⁻¹) : M) * m) := fun hu =>
      hm ((Units.isUnit_units_mul g⁻¹ m).mp hu)
    exact LinearMap.congr_fun (tensorRegularFunctional_comp_eq_zero A B φ rX _ (hφ _ hm')) z

/-- Carry a splitting through an equivariant linear equivalence. -/
private def transportSplitRegular {A : Representation k M W} (S : SplitRegular A)
    {Y : Type*} [AddCommGroup Y] [Module k Y] (D : Representation k M Y)
    (e : W ≃ₗ[k] Y) (he : ∀ m z, e (A m z) = D m (e z)) : SplitRegular D := by
  have he' (m : M) (y : Y) : e.symm (D m y) = A m (e.symm y) := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  refine {
    inclusion := e.toLinearMap.comp S.inclusion
    projection := S.projection.comp e.symm.toLinearMap
    split := ?_
    inclusion_units := ?_
    projection_units := ?_
    inclusion_nonunits := ?_
    projection_nonunits := ?_ }
  · intro f
    change S.projection (e.symm (e (S.inclusion f))) = f
    rw [e.symm_apply_apply, S.split]
  · intro h f
    change e (S.inclusion (fun g => f (h⁻¹ * g))) = D (h : M) (e (S.inclusion f))
    rw [S.inclusion_units, he]
  · intro h y
    change S.projection (e.symm (D (h : M) y)) = fun g => S.projection (e.symm y) (h⁻¹ * g)
    rw [he', S.projection_units]
  · intro m hm f
    change D m (e (S.inclusion f)) = 0
    rw [← he, S.inclusion_nonunits m hm, map_zero]
  · intro m hm y
    change S.projection (e.symm (D m y)) = 0
    rw [he', S.projection_nonunits m hm]

section Components

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {T : ι → Type*} [∀ i, AddCommGroup (T i)] [∀ i, Module k (T i)]

/-- The componentwise diagonal action on the tensor products with each summand. -/
private def tensorComponentAction (A : Representation k M U) (B : ∀ i, Representation k M (T i)) :
    Representation k M (∀ i, U ⊗[k] T i) where
  toFun m := LinearMap.piMap (fun i => (A.tprod (B i)) m)
  map_one' := by
    apply LinearMap.ext
    intro z
    funext i
    change (A.tprod (B i)) 1 (z i) = z i
    rw [map_one, Module.End.one_apply]
  map_mul' m n := by
    apply LinearMap.ext
    intro z
    funext i
    change (A.tprod (B i)) (m * n) (z i) = (A.tprod (B i)) m ((A.tprod (B i)) n (z i))
    exact action_mul_apply (A.tprod (B i)) m n (z i)

/-- Put the splitting in the product of components expected by the Fitting decomposition.
For tensor-power inputs each component is a tensor product of the two indicated degrees. -/
private def splitTensorComponents (A : Representation k M U) (B : ∀ i, Representation k M (T i))
    (S : SplitRegular (A.tprod (Representation.directSum B))) :
    SplitRegular (tensorComponentAction A B) := by
  let e := (TensorProduct.directSumRight k k U T).trans
    (DirectSum.linearEquivFunOnFintype k ι (fun i => U ⊗[k] T i))
  refine transportSplitRegular S (tensorComponentAction A B) e (fun m => ?_)
  have he : e.toLinearMap.comp ((A.tprod (Representation.directSum B)) m) =
      ((tensorComponentAction A B) m).comp e.toLinearMap := by
    apply TensorProduct.ext'
    intro u x
    funext i
    change (TensorProduct.directSumRight k k U T
      ((A.tprod (Representation.directSum B)) m (u ⊗ₜ[k] x))) i =
      (A.tprod (B i)) m ((TensorProduct.directSumRight k k U T (u ⊗ₜ[k] x)) i)
    simp only [Representation.tprod_apply, TensorProduct.map_tmul,
      TensorProduct.directSumRight_tmul] <;> rfl
  exact LinearMap.congr_fun he

end Components

end

end Retraction

section Fitting

private theorem fitting_of_eigenvector
    {k M W : Type*} [Field k] [Monoid M] [AddCommGroup W] [Module k W]
    [Module.Finite k W] (a : M → Module.End k W) (B : Module.End k W)
    (hcomm : ∀ m, Commute (a m) B)
    (hkill : ∀ m, ¬ IsUnit m → ∀ x, a m (B x) = 0)
    {v : W} {c : k} (hv : v ≠ 0) (hc : c ≠ 0) (heig : B v = c • v) :
    ∃ L C : Submodule k W, L ≠ ⊥ ∧ IsCompl L C ∧
      (∀ m x, x ∈ L → a m x ∈ L) ∧
      (∀ m x, x ∈ C → a m x ∈ C) ∧
      (∀ m, ¬ IsUnit m → ∀ x, x ∈ L → a m x = 0) := by
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
    (LinearMap.eventually_isCompl_ker_pow_range_pow B)
  let T := B ^ (n + 1)
  have hpow (p : ℕ) : (B ^ p) v = c ^ p • v := by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [pow_succ' B p, Module.End.mul_apply, ih, map_smul, heig, smul_smul, pow_succ c p]
  have hcommApply (m : M) (x : W) : a m (T x) = T (a m x) :=
    DFunLike.congr_fun ((hcomm m).pow_right (n + 1)).eq x
  refine ⟨T.range, T.ker, ?_, (hn (n + 1) (Nat.le_succ n)).symm, ?_, ?_, ?_⟩
  · intro h
    have hx := LinearMap.mem_range_self T v
    rw [h, Submodule.mem_bot] at hx
    have hcv : c ^ (n + 1) • v ≠ 0 := smul_ne_zero (pow_ne_zero _ hc) hv
    exact hcv ((hpow (n + 1)).symm.trans hx)
  · intro m x hx
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    exact LinearMap.mem_range.mpr ⟨a m y, (hcommApply m y).symm⟩
  · intro m x hx
    apply LinearMap.mem_ker.mpr
    rw [← hcommApply m x, LinearMap.mem_ker.mp hx, map_zero]
  · intro m hm x hx
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    change a m ((B ^ (n + 1)) y) = 0
    rw [pow_succ', Module.End.mul_apply]
    exact hkill m hm _

/-- A split inflated regular representation in a finite graded sum forces a nonzero
summand killed by all nonunits in some component, with an invariant complement. -/
private theorem exists_killed_summand_of_split_regular
    {k M ι : Type*} [Field k] [Monoid M] [Fintype ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, Module.Finite k (V i)] (a : ∀ i, M → Module.End k (V i))
    (j : (Mˣ → k) →ₗ[k] (∀ i, V i)) (r : (∀ i, V i) →ₗ[k] (Mˣ → k))
    (hsplit : ∀ f, r (j f) = f)
    (hj : ∀ (g : Mˣ) f, j (fun h => f (g⁻¹ * h)) = fun i => a i (g : M) (j f i))
    (hr : ∀ (g : Mˣ) x, r (fun i => a i (g : M) (x i)) = fun h => r x (g⁻¹ * h))
    (hj₀ : ∀ m, ¬ IsUnit m → ∀ f i, a i m (j f i) = 0)
    (hr₀ : ∀ m, ¬ IsUnit m → ∀ (x : ∀ i, V i), r (fun i => a i m (x i)) = 0) :
    ∃ (i : ι) (L C : Submodule k (V i)), L ≠ ⊥ ∧ IsCompl L C ∧
      (∀ m x, x ∈ L → a i m x ∈ L) ∧
      (∀ m x, x ∈ C → a i m x ∈ C) ∧
      (∀ m, ¬ IsUnit m → ∀ x, x ∈ L → a i m x = 0) := by
  classical
  let norm : Mˣ → k := fun _ => 1
  let w := j norm
  have hw : w ≠ 0 := by
    intro h
    have hz : norm = 0 := calc
      norm = r w := (hsplit norm).symm
      _ = 0 := by rw [h, map_zero]
    exact one_ne_zero (congrFun hz (1 : Mˣ))
  have hwFixed (g : Mˣ) : (fun i => a i (g : M) (w i)) = w :=
    (hj g norm).symm
  have hsingle (m : M) (i : ι) (x : V i) :
      (fun l => a l m (Pi.single i x l)) = Pi.single i (a i m x) := by
    funext l
    by_cases h : l = i
    · subst l
      simp only [Pi.single_eq_same]
    · simp only [Pi.single_eq_of_ne h, map_zero]
  have hsum : (∑ i, j (r (Pi.single i (w i)))) = w := by
    rw [← map_sum j, ← map_sum r, LinearMap.sum_single_apply]
    exact congrArg j (hsplit norm)
  obtain ⟨i, hi⟩ : ∃ i, j (r (Pi.single i (w i))) ≠ 0 := by
    by_contra hn
    apply hw
    rw [← hsum]
    apply Finset.sum_eq_zero
    intro i _
    by_contra hi
    exact hn ⟨i, hi⟩
  let f := r (Pi.single i (w i))
  let c := f 1
  have hf : f = c • norm := by
    funext g
    have h := hr g (Pi.single i (w i))
    rw [hsingle (g : M) i (w i), congrFun (hwFixed g) i] at h
    have hg := congrFun h g
    change f g = f (g⁻¹ * g) at hg
    change f g = c * 1
    simpa only [inv_mul_cancel, mul_one] using hg
  have hz : j (r (Pi.single i (w i))) = c • w := by
    change j f = c • j norm
    rw [hf, map_smul]
  have hc : c ≠ 0 := by
    intro h
    apply hi
    rw [hz, h, zero_smul]
  have hwi : w i ≠ 0 := by
    intro h
    apply hi
    rw [h, Pi.single_zero, map_zero, map_zero]
  let B : Module.End k (V i) :=
    (LinearMap.proj i).comp ((j.comp r).comp (LinearMap.single k V i))
  have heig : B (w i) = c • w i := congrFun hz i
  have hcomm (m : M) : Commute (a i m) B := by
    change a i m * B = B * a i m
    apply LinearMap.ext
    intro x
    change a i m (j (r (Pi.single i x)) i) = j (r (Pi.single i (a i m x))) i
    rw [← hsingle m i x]
    by_cases hm : IsUnit m
    · obtain ⟨g, rfl⟩ := hm
      rw [hr]
      exact (congrFun (hj g (r (Pi.single i x))) i).symm
    · rw [hj₀ m hm (r (Pi.single i x)) i, hr₀ m hm (Pi.single i x), j.map_zero]
      rfl
  have hkill (m : M) (hm : ¬ IsUnit m) (x : V i) : a i m (B x) = 0 :=
    hj₀ m hm (r (Pi.single i x)) i
  obtain ⟨L, C, hL, hLC, hLi, hCi, hL₀⟩ :=
    fitting_of_eigenvector (a i) B hcomm hkill hwi hc heig
  exact ⟨i, L, C, hL, hLC, hLi, hCi, hL₀⟩

end Fitting

section Integration

noncomputable section

variable {k M V : Type*} [Field k] [Monoid M] [AddCommGroup V] [Module k V]

/-- The tensor power has an internal direct sum of two invariant subspaces whose
first summand is nonzero and is annihilated by all nonunits. The restriction of
the first summand to `Mˣ` gives the unit-group module for its extension by zero. -/
private def HasKilledSummand (ρ : Representation k M V) (n : ℕ) : Prop :=
  ∃ L C : Submodule k (TensorPower k n V), L ≠ ⊥ ∧ IsCompl L C ∧
    (∀ m x, x ∈ L → tensorPowerRep ρ n m x ∈ L) ∧
    (∀ m x, x ∈ C → tensorPowerRep ρ n m x ∈ C) ∧
    (∀ m, ¬ IsUnit m → ∀ x, x ∈ L → tensorPowerRep ρ n m x = 0)

/-- The degree-addition equivalence intertwines the two diagonal actions. On
pure tensors its inverse splits the slots along `finSumFinEquiv`. -/
private theorem mulEquiv_intertwines (ρ : Representation k M V) (a b : ℕ) (m : M)
    (z : TensorPower k a V ⊗[k] TensorPower k b V) :
    let e : TensorPower k a V ⊗[k] TensorPower k b V ≃ₗ[k] TensorPower k (a + b) V :=
      TensorPower.mulEquiv
    e (((tensorPowerRep ρ a).tprod (tensorPowerRep ρ b)) m z) =
      tensorPowerRep ρ (a + b) m (e z) := by
  let e : TensorPower k a V ⊗[k] TensorPower k b V ≃ₗ[k] TensorPower k (a + b) V :=
    TensorPower.mulEquiv
  change e (((tensorPowerRep ρ a).tprod (tensorPowerRep ρ b)) m z) =
    tensorPowerRep ρ (a + b) m (e z)
  have hinv : e.symm.toLinearMap.comp (tensorPowerRep ρ (a + b) m) =
      (((tensorPowerRep ρ a).tprod (tensorPowerRep ρ b)) m).comp e.symm.toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    change e.symm (PiTensorProduct.map (fun _ : Fin (a + b) => ρ m)
        (PiTensorProduct.tprod k v)) =
      TensorProduct.map (PiTensorProduct.map (fun _ : Fin a => ρ m))
        (PiTensorProduct.map (fun _ : Fin b => ρ m)) (e.symm (PiTensorProduct.tprod k v))
    simp only [e, TensorPower.mulEquiv, LinearEquiv.symm_trans_apply,
      PiTensorProduct.map_tprod, PiTensorProduct.reindex_symm, PiTensorProduct.reindex_tprod,
      PiTensorProduct.tmulEquiv_symm_apply, TensorProduct.map_tmul]
  apply e.symm.injective
  have h := LinearMap.congr_fun hinv (e z)
  change e.symm (tensorPowerRep ρ (a + b) m (e z)) =
    ((tensorPowerRep ρ a).tprod (tensorPowerRep ρ b)) m (e.symm (e z)) at h
  simpa only [LinearEquiv.symm_apply_apply] using h.symm

private def componentRepresentation {ι : Type*} {T : ι → Type*}
    [∀ i, AddCommGroup (T i)] [∀ i, Module k (T i)]
    (B : ∀ i, Representation k M (T i)) : Representation k M (∀ i, T i) where
  toFun m := LinearMap.piMap (fun i => B i m)
  map_one' := by
    apply LinearMap.ext
    intro z
    funext i
    change B i 1 (z i) = z i
    rw [map_one, Module.End.one_apply]
  map_mul' m n := by
    apply LinearMap.ext
    intro z
    funext i
    change B i (m * n) (z i) = B i m (B i n (z i))
    rw [map_mul, Module.End.mul_apply]

/-- For a nonzero input module the degree can be chosen positive, over any field. -/
private theorem exists_positive_killed_summand [Finite M] [FiniteDimensional k V] [Nontrivial V]
    (ρ : Representation k M V) (hreflect : ∀ m : M, ρ m = 1 → m = 1) :
    ∃ n : ℕ, 0 < n ∧ HasKilledSummand ρ n := by
  classical
  letI : Finite Mˣ := Finite.of_injective (Units.val : Mˣ → M) Units.val_injective
  letI : Fintype Mˣ := Fintype.ofFinite Mˣ
  obtain ⟨r, hr, q, φ, hpair, hq, hφ⟩ := exists_pure_annihilating_pair ρ hreflect
  let A := tensorPowerRep ρ r
  have hq' (m : M) (hm : ¬ IsUnit m) : A m q = 0 := hq m hm
  have hφ' (m : M) (hm : ¬ IsUnit m) : φ.comp (A m) = 0 := hφ m hm
  let I := Finset {g : Mˣ // g ≠ 1}
  let B (s : I) := tensorPowerRep ρ s.card
  let BSum := Representation.directSum B
  let CUnits := BSum.comp (Units.coeHom M)
  obtain ⟨x, coefficient, hδ⟩ := exists_unit_delta_tensor_coefficient ρ hreflect
  have hδ' (g : Mˣ) : coefficient (CUnits g x) = delta k 1 g := by
    have h := hδ g
    change coefficient (CUnits g x) = delta k 1 g at h
    exact h
  let jX := regularInclusion (k := k) (fun g : Mˣ => CUnits g x)
  let rX := regularProjection CUnits coefficient
  obtain ⟨hsplit, hj, _⟩ := split_of_delta_coefficient CUnits x coefficient hδ'
  have hj' (g : Mˣ) (f : Mˣ → k) :
      jX (fun h => f (g⁻¹ * h)) = BSum (g : M) (jX f) := hj g f
  let splitTensor := tensorSplitRegular A BSum q φ hpair hq' hφ' jX rX hsplit hj'
  let splitComponents := splitTensorComponents A B splitTensor
  let powers (s : I) := tensorPowerRep ρ (r + s.card)
  let e : (∀ s : I, TensorPower k r V ⊗[k] TensorPower k s.card V) ≃ₗ[k]
      (∀ s : I, TensorPower k (r + s.card) V) :=
    LinearEquiv.piCongrRight (fun _ => TensorPower.mulEquiv)
  let splitPowers : SplitRegular (componentRepresentation powers) :=
    transportSplitRegular splitComponents (componentRepresentation powers) e (by
      intro m z
      funext s
      exact mulEquiv_intertwines ρ r s.card m (z s))
  obtain ⟨s, L, C, hL, hLC, hLi, hCi, hL₀⟩ :=
    exists_killed_summand_of_split_regular
      (k := k) (M := M) (ι := I)
      (V := fun s : I => TensorPower k (r + s.card) V)
      (fun s m => powers s m) splitPowers.inclusion splitPowers.projection splitPowers.split
      splitPowers.inclusion_units splitPowers.projection_units
      (fun m hm f s =>
        congrArg (fun z : ∀ t : I, TensorPower k (r + t.card) V => z s)
          (splitPowers.inclusion_nonunits m hm f))
      splitPowers.projection_nonunits
  exact ⟨r + s.card, Nat.lt_of_lt_of_le hr (Nat.le_add_right r s.card),
    L, C, hL, hLC, hLi, hCi, hL₀⟩

/-- For a zero representation the reflecting premise forces every monoid element
to be the identity. The degree-zero tensor power is the coefficient field, and
every positive tensor power is zero. -/
private theorem killed_summand_iff_degree_zero [Subsingleton V]
    (ρ : Representation k M V) (hreflect : ∀ m : M, ρ m = 1 → m = 1) (n : ℕ) :
    HasKilledSummand ρ n ↔ n = 0 := by
  constructor
  · rintro ⟨L, _, hL, _⟩
    by_contra hn
    have hzero : (LinearMap.id : TensorPower k n V →ₗ[k] TensorPower k n V) = 0 := by
      apply PiTensorProduct.ext
      apply MultilinearMap.ext
      intro v
      change PiTensorProduct.tprod k v = 0
      exact (PiTensorProduct.tprod k).map_coord_zero (m := v)
        (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n) (Subsingleton.elim _ _)
    apply hL
    apply (Submodule.eq_bot_iff L).mpr
    intro x _
    simpa only [LinearMap.id_apply, LinearMap.zero_apply] using LinearMap.congr_fun hzero x
  · rintro rfl
    let e : k ≃ₗ[k] TensorPower k 0 V := TensorPower.algebraMap₀
    letI : Nontrivial (TensorPower k 0 V) :=
      nontrivial_of_ne (e 1) (e 0) (fun h => one_ne_zero (e.injective h))
    refine ⟨⊤, ⊥, top_ne_bot, isCompl_top_bot, ?_, ?_, ?_⟩
    · intro m x hx
      exact Submodule.mem_top
    · intro m x hx
      rw [Submodule.mem_bot] at hx ⊢
      rw [hx, map_zero]
    · intro m hm x hx
      have h1 : m = 1 := hreflect m (LinearMap.ext (fun _ => Subsingleton.elim _ _))
      exact (hm (h1.symm ▸ isUnit_one)).elim

/-- Conjecture 3A.2 in its natural-degree form over an algebraically closed field.
The component theorems apply in arbitrary characteristic over any field. -/
private theorem conjecture_3A_2 [IsAlgClosed k] [Finite M] [FiniteDimensional k V]
    (ρ : Representation k M V) (hreflect : ∀ m : M, ρ m = 1 → m = 1) :
    ∃ n : ℕ, HasKilledSummand ρ n := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · letI : Subsingleton V := hV
    exact ⟨0, (killed_summand_iff_degree_zero ρ hreflect 0).2 rfl⟩
  · letI : Nontrivial V := hV
    obtain ⟨n, _, h⟩ := exists_positive_killed_summand ρ hreflect
    exact ⟨n, h⟩

end

end Integration

section Statement

variable {k M V : Type*} [Field k] [Monoid M] [AddCommGroup V] [Module k V]

/-- The degree-n diagonal representation has a nonzero invariant summand L and
an invariant complement C. The action on L restricts to W on the group of units
and is zero on every nonunit, so L carries the source's Ind(W). -/
def HasIndSummand (ρ : Representation k M V) (n : ℕ) : Prop :=
  let A := tensorPowerRep ρ n
  ∃ (L C : Submodule k (TensorPower k n V)) (hL : ∀ m : M, L ≤ L.comap (A m)),
    L ≠ ⊥ ∧ IsCompl L C ∧ (∀ m : M, C ≤ C.comap (A m)) ∧
      ∃ W : Representation k Mˣ L,
        (A.subrepresentation L hL).comp (Units.coeHom M) = W ∧
          (∀ m : M, ¬ IsUnit m → A.subrepresentation L hL m = 0)

end Statement

/-- Conjecture 3A.2 in natural degree over an algebraically closed field of
arbitrary characteristic. Degree zero includes the case of a zero input module. -/
def claim : Prop :=
  ∀ (k : Type u) (M : Type v) (V : Type w)
    [Field k] [IsAlgClosed k] [Monoid M] [Finite M]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k M V),
    (∀ m : M, ρ m = 1 → m = 1) → ∃ n : ℕ, HasIndSummand ρ n

theorem result : claim := by
  intro k M V _ _ _ _ _ _ _ ρ hreflect
  obtain ⟨n, L, C, hLne, hLC, hLi, hCi, hLzero⟩ := conjecture_3A_2 ρ hreflect
  let A := tensorPowerRep ρ n
  have hL : ∀ m : M, L ≤ L.comap (A m) := fun m _ hx => hLi m _ hx
  let W := (A.subrepresentation L hL).comp (Units.coeHom M)
  refine ⟨n, L, C, hL, hLne, hLC, fun m _ hx => hCi m _ hx, W, rfl, ?_⟩
  intro m hm
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change A m (x : TensorPower k n V) = 0
  exact hLzero m hm (x : TensorPower k n V) x.property

end D5.S3.HomologicalAlgebra.HeTubbenhauerTensorPowerSummand
