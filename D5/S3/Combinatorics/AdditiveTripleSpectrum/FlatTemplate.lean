/- GID: D5/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate
   generality: G
   mirror-B: D5/B/S3/Combinatorics/AdditiveTripleSpectrum/FlatTemplate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Dimension.Constructions]
   utility: none
   digest: Fixed coordinate templates classify disjoint unions of affine flats by their injective linear images up to translation. -/

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.AdditiveTripleSpectrum

variable {ℓ n : ℕ}

/-- Offset coordinates are indexed by the components after the first. -/
abbrev TemplateOffsetIndex (ℓ : ℕ) := {i : Fin ℓ // i.val ≠ 0}

/-- Independent direction coordinates for each component, followed by the offset coordinates. -/
abbrev FlatTemplateSpace (d : Fin ℓ → ℕ) :=
  (∀ i : Fin ℓ, Fin (d i) → ZMod 3) × (TemplateOffsetIndex ℓ → ZMod 3)

/-- The first offset is zero. Every later offset is its own coordinate vector. -/
def templateOffset (i : Fin ℓ) : TemplateOffsetIndex ℓ → ZMod 3 :=
  if h : i.val ≠ 0 then Pi.single ⟨i, h⟩ 1 else 0

private theorem templateOffset_injective : Function.Injective (@templateOffset ℓ) := by
  intro i j hij
  by_contra hne
  by_cases hi : i.val ≠ 0
  · have h := congrFun hij (⟨i, hi⟩ : TemplateOffsetIndex ℓ)
    by_cases hj : j.val ≠ 0
    · have hji : (⟨j, hj⟩ : TemplateOffsetIndex ℓ) ≠ ⟨i, hi⟩ :=
        fun hEq => hne (congrArg Subtype.val hEq).symm
      simp [templateOffset, hi, hj, Pi.single_eq_of_ne hji.symm] at h
    · simp [templateOffset, hi, hj] at h
  · have hj : j.val ≠ 0 := fun hj => hne (Fin.ext ((not_ne_iff.mp hi).trans hj.symm))
    have h := congrFun hij (⟨j, hj⟩ : TemplateOffsetIndex ℓ)
    simp [templateOffset, hi, hj] at h

/-- A direction vector supported in component `i`. -/
def templateDirection (d : Fin ℓ → ℕ) (i : Fin ℓ) :
    (Fin (d i) → ZMod 3) →ₗ[ZMod 3] FlatTemplateSpace d :=
  LinearMap.inl _ _ _ ∘ₗ LinearMap.single (ZMod 3) (fun j => Fin (d j) → ZMod 3) i

/-- The point with direction coordinate `u` in component `i`. -/
def templatePoint (d : Fin ℓ → ℕ) (i : Fin ℓ) (u : Fin (d i) → ZMod 3) :
    FlatTemplateSpace d :=
  (0, templateOffset i) + templateDirection d i u

private theorem templatePoint_injective (d : Fin ℓ → ℕ) (i : Fin ℓ) :
    Function.Injective (templatePoint d i) := by
  intro u v h
  have hcoord := congrArg (fun x : FlatTemplateSpace d => x.1 i) h
  simpa [templatePoint, templateDirection, LinearMap.single_apply] using hcoord

/-- The coordinate affine flat for the specified component. -/
def templateFlat (d : Fin ℓ → ℕ) (i : Fin ℓ) : Set (FlatTemplateSpace d) :=
  Set.range (templatePoint d i)

/-- The fixed union of the coordinate affine flats. -/
def flatTemplate (d : Fin ℓ → ℕ) : Set (FlatTemplateSpace d) :=
  ⋃ i, templateFlat d i

theorem templateFlat_pairwiseDisjoint (d : Fin ℓ → ℕ) :
    Pairwise (fun i j => Disjoint (templateFlat d i) (templateFlat d j)) := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  rintro x ⟨u, rfl⟩ ⟨v, hv⟩
  apply hij (templateOffset_injective ?_)
  simpa [templatePoint, templateDirection] using (congrArg Prod.snd hv).symm

theorem finrank_flatTemplateSpace (d : Fin ℓ → ℕ) :
    Module.finrank (ZMod 3) (FlatTemplateSpace d) = (∑ i, d i) + (ℓ - 1) := by
  have e : TemplateOffsetIndex ℓ ≃ Fin (ℓ - 1) :=
    { toFun := fun i => ⟨i.val.val - 1, by have := i.val.isLt; have := i.property; omega⟩
      invFun := fun j => ⟨⟨j.val + 1, by have := j.isLt; omega⟩, Nat.succ_ne_zero _⟩
      left_inv := fun i => Subtype.ext (Fin.ext (by have := i.property; dsimp; omega))
      right_inv := fun j => Fin.ext rfl }
  rw [Module.finrank_prod, Module.finrank_pi_fintype (R := ZMod 3) (ι := Fin ℓ)]
  simp only [Module.finrank_pi, Fintype.card_fin, Fintype.card_congr e]

theorem ncard_flatTemplate (d : Fin ℓ → ℕ) :
    (flatTemplate d).ncard = ∑ i, 3 ^ d i := by
  classical
  let point (p : Σ i : Fin ℓ, Fin (d i) → ZMod 3) : flatTemplate d :=
    ⟨templatePoint d p.1 p.2, Set.mem_iUnion.mpr ⟨p.1, p.2, rfl⟩⟩
  have hinj : Function.Injective point := by
    rintro ⟨i, u⟩ ⟨j, v⟩ h
    have hpoint : templatePoint d i u = templatePoint d j v := congrArg Subtype.val h
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.mp (templateFlat_pairwiseDisjoint d hne) ⟨u, rfl⟩ ⟨v, hpoint.symm⟩
    subst j
    rw [templatePoint_injective d i hpoint]
  have hsurj : Function.Surjective point := by
    rintro ⟨x, hx⟩
    obtain ⟨i, u, rfl⟩ := Set.mem_iUnion.mp hx
    exact ⟨⟨i, u⟩, rfl⟩
  rw [← Set.fintypeCard_eq_ncard, ← Fintype.card_congr (Equiv.ofBijective point ⟨hinj, hsurj⟩),
    Fintype.card_sigma]
  simp

/-- The affine flat obtained by translating a subspace. -/
def translatedSubmodule (a : Fin n → ZMod 3) (U : Submodule (ZMod 3) (Fin n → ZMod 3)) :
    Set (Fin n → ZMod 3) :=
  (fun u => a + u) '' (U : Set (Fin n → ZMod 3))

/-- A disjoint affine-flat decomposition with its prescribed ordered dimension list. -/
def HasFlatDecomposition (d : Fin ℓ → ℕ) (B : Set (Fin n → ZMod 3)) : Prop :=
  ∃ (b : Fin ℓ → Fin n → ZMod 3) (U : Fin ℓ → Submodule (ZMod 3) (Fin n → ZMod 3)),
    (∀ i, Module.finrank (ZMod 3) (U i) = d i) ∧
    Pairwise (fun i j => Disjoint (translatedSubmodule (b i) (U i))
      (translatedSubmodule (b j) (U j))) ∧
    B = ⋃ i, translatedSubmodule (b i) (U i)

private theorem exists_reference (b : Fin ℓ → Fin n → ZMod 3) :
    ∃ a, ∀ i : Fin ℓ, i.val = 0 → b i = a := by
  cases ℓ with
  | zero => exact ⟨0, fun i => i.elim0⟩
  | succ ℓ => exact ⟨b 0, fun i hi => congrArg b (Fin.ext hi)⟩

/-- A disjoint union of affine flats of dimensions `d` is precisely a translate of a
linear image of the fixed template under a map injective on the template. -/
theorem hasFlatDecomposition_iff (d : Fin ℓ → ℕ) (B : Set (Fin n → ZMod 3)) :
    HasFlatDecomposition d B ↔
      ∃ (a : Fin n → ZMod 3) (φ : FlatTemplateSpace d →ₗ[ZMod 3] (Fin n → ZMod 3)),
        Set.InjOn φ (flatTemplate d) ∧ B = (fun x => a + x) '' (φ '' flatTemplate d) := by
  classical
  simp only [Set.image_image]
  constructor
  · rintro ⟨b, U, hdim, hdisj, rfl⟩
    obtain ⟨a, ha⟩ := exists_reference b
    let e (i : Fin ℓ) : (Fin (d i) → ZMod 3) ≃ₗ[ZMod 3] U i :=
      (Module.finBasisOfFinrankEq (ZMod 3) (U i) (hdim i)).equivFun.symm
    let f (i : Fin ℓ) := (U i).subtype ∘ₗ (e i).toLinearMap
    let g (j : TemplateOffsetIndex ℓ) :
        ZMod 3 →ₗ[ZMod 3] (Fin n → ZMod 3) :=
      LinearMap.id.smulRight (b j.val - a)
    let φ : FlatTemplateSpace d →ₗ[ZMod 3] (Fin n → ZMod 3) :=
      (LinearMap.lsum _ _ (ZMod 3) f).coprod (LinearMap.lsum _ _ (ZMod 3) g)
    have hpoint (i : Fin ℓ) (u : Fin (d i) → ZMod 3) :
        a + φ (templatePoint d i u) = b i + (e i u : Fin n → ZMod 3) := by
      have hoff : (LinearMap.lsum _ _ (ZMod 3) g) (templateOffset i) = b i - a := by
        by_cases hi : i.val ≠ 0
        · rw [templateOffset, dite_eq_left hi, LinearMap.lsum_piSingle]
          simp [g]
        · simp [templateOffset, hi, ha i (not_ne_iff.mp hi)]
      have hdir : φ (templateDirection d i u) = (e i u : Fin n → ZMod 3) := by
        change (LinearMap.lsum _ _ (ZMod 3) f) (Pi.single i u) +
          (LinearMap.lsum _ _ (ZMod 3) g) 0 = _
        rw [LinearMap.lsum_piSingle, map_zero, add_zero]
        rfl
      simp only [templatePoint, map_add, hdir]
      rw [show φ (0, templateOffset i) = b i - a by simpa [φ] using hoff]
      rw [← add_assoc, add_comm a, sub_add_cancel]
    refine ⟨a, φ, ?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨i, u, rfl⟩ := Set.mem_iUnion.mp hx
      obtain ⟨j, v, rfl⟩ := Set.mem_iUnion.mp hy
      have hab := congrArg (a + ·) hxy
      rw [hpoint, hpoint] at hab
      have hij : i = j := by
        by_contra hn
        exact Set.disjoint_left.mp (hdisj hn)
          ⟨(e i u : Fin n → ZMod 3), (e i u).property, rfl⟩
          ⟨(e j v : Fin n → ZMod 3), (e j v).property, hab.symm⟩
      subst j
      have huv : u = v := (e i).injective (Subtype.ext (add_left_cancel hab))
      exact congrArg (templatePoint d i) huv
    · ext z
      constructor
      · intro hz
        obtain ⟨i, w, hw, rfl⟩ := Set.mem_iUnion.mp hz
        obtain ⟨u, hu⟩ := (e i).surjective ⟨w, hw⟩
        refine ⟨templatePoint d i u, Set.mem_iUnion.mpr ⟨i, u, rfl⟩, ?_⟩
        change a + φ (templatePoint d i u) = b i + w
        rw [hpoint, hu]
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨i, u, rfl⟩ := Set.mem_iUnion.mp hx
        change a + φ (templatePoint d i u) ∈ ⋃ i, translatedSubmodule (b i) (U i)
        rw [hpoint]
        exact Set.mem_iUnion.mpr ⟨i, _, (e i u).property, rfl⟩
  · rintro ⟨a, φ, hinj, rfl⟩
    let f (i : Fin ℓ) := φ ∘ₗ templateDirection d i
    let b (i : Fin ℓ) := a + φ (0, templateOffset i)
    have hpoint (i : Fin ℓ) (u : Fin (d i) → ZMod 3) :
        a + φ (templatePoint d i u) = b i + f i u := by
      simp [templatePoint, b, f, add_assoc]
    have himage (i : Fin ℓ) :
        (fun x => a + φ x) '' templateFlat d i = translatedSubmodule (b i) (LinearMap.range (f i)) := by
      ext z
      constructor
      · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
        exact ⟨f i u, ⟨u, rfl⟩, (hpoint i u).symm⟩
      · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
        exact ⟨templatePoint d i u, ⟨u, rfl⟩, hpoint i u⟩
    refine ⟨b, fun i => LinearMap.range (f i), ?_, ?_, ?_⟩
    · intro i
      have hf : Function.Injective (f i) := by
        intro u v huv
        apply templatePoint_injective d i
        apply hinj (Set.mem_iUnion.mpr ⟨i, u, rfl⟩) (Set.mem_iUnion.mpr ⟨i, v, rfl⟩)
        exact add_left_cancel ((hpoint i u).trans ((congrArg (b i + ·) huv).trans (hpoint i v).symm))
      rw [LinearMap.finrank_range_of_inj hf, Module.finrank_pi, Fintype.card_fin]
    · intro i j hij
      rw [← himage i, ← himage j]
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      have heq := hinj (Set.mem_iUnion.mpr ⟨j, hy⟩) (Set.mem_iUnion.mpr ⟨i, hx⟩)
        (add_left_cancel hxy)
      exact Set.disjoint_left.mp (templateFlat_pairwiseDisjoint d hij) hx (heq ▸ hy)
    · rw [flatTemplate, Set.image_iUnion]
      exact Set.iUnion_congr himage

end D5.S3.Combinatorics.AdditiveTripleSpectrum
