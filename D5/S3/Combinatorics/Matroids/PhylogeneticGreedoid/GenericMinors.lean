/- GID: D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Matroids/PhylogeneticGreedoid/GenericMinors
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Independent matrix variables preserve a unit leading coefficient and multiaffinity. -/

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.BlockMinors
import Mathlib.Algebra.MvPolynomial.Variables

section

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Generic

open MvPolynomial Finset

variable {ι κ α R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Each row of the matching contributes its own variable, indexed by row and column. -/
noncomputable def matchingExponent (f : ι → κ) : (ι × κ) →₀ ℕ :=
  ∑ i, Finsupp.single (i, f i) 1

private theorem matchingExponent_apply (f : ι → κ) (i : ι) (c : κ) [DecidableEq κ] :
    matchingExponent f (i, c) = if f i = c then 1 else 0 := by
  rw [matchingExponent, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single i]
  · simp [Finsupp.single_apply, eq_comm]
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

private theorem matchingExponent_injective :
    Function.Injective (matchingExponent (ι := ι) (κ := κ)) := by
  classical
  intro f g h
  funext i
  have hi := DFunLike.congr_fun h (i, g i)
  rw [matchingExponent_apply, matchingExponent_apply] at hi
  by_contra hne
  simp [hne] at hi

/-- A generic minor with fixed row labels and the given enumeration of its columns. -/
noncomputable def genericMinor (e : ι ↪ κ) : MvPolynomial (ι × κ) R :=
  (Matrix.of fun i j => (X (i, e j) : MvPolynomial (ι × κ) R)).det

private theorem genericMinor_eq_sum (e : ι ↪ κ) :
    genericMinor (R := R) e =
      ∑ π : Equiv.Perm ι,
        monomial (matchingExponent (e ∘ π)) ((Equiv.Perm.sign π : ℤ) : R) := by
  let M : Matrix ι ι (MvPolynomial (ι × κ) R) := Matrix.of fun i j => X (i, e j)
  change M.det = _
  rw [← Matrix.det_transpose M, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro π _
  rw [matchingExponent, monomial_sum_index, map_intCast]
  rfl

/-- A monomial from one generic minor selects exactly its own summand and permutation
in a weighted sum of generic minors with distinct column sets. The weights are
constants in the parent variables, and may themselves be polynomials. -/
theorem coeff_weighted_genericMinors (s : Finset α) (e : α → ι ↪ κ) (b : α → R)
    (he : Set.InjOn (fun a => Set.range (e a)) (↑s : Set α))
    {a : α} (ha : a ∈ s) (π : Equiv.Perm ι) :
    (∑ j ∈ s, C (b j) * genericMinor (e j)).coeff (matchingExponent (e a ∘ π)) =
      ((Equiv.Perm.sign π : ℤ) : R) * b a := by
  classical
  simp only [genericMinor_eq_sum, mul_sum, coeff_sum, coeff_C_mul, coeff_monomial]
  have isolate (j : α) (hj : j ∈ s) (τ : Equiv.Perm ι)
      (h : matchingExponent (e j ∘ τ) = matchingExponent (e a ∘ π)) :
      j = a := by
    apply he hj ha
    have hfun := matchingExponent_injective h
    simpa only [Set.range_comp, Equiv.range_eq_univ, Set.image_univ] using
      congrArg Set.range hfun
  rw [Finset.sum_eq_single_of_mem a ha]
  · rw [Finset.sum_eq_single_of_mem π (Finset.mem_univ _)]
    · simp [mul_comm]
    · intro τ _ hτ
      have hne : matchingExponent (e a ∘ τ) ≠ matchingExponent (e a ∘ π) := by
        intro h
        apply hτ
        ext i
        exact (e a).injective (congrFun (matchingExponent_injective h) i)
      simp [hne]
  · intro j hj hja
    apply Finset.sum_eq_zero
    intro τ _
    have hne : matchingExponent (e j ∘ τ) ≠ matchingExponent (e a ∘ π) :=
      fun h => hja (isolate j hj τ h)
    simp [hne]

/-- Taking two successive coefficients after separating the variable types is
the same as taking the coefficient of the combined exponent. -/
theorem coeff_sumRingEquiv {σ τ : Type*} (p : MvPolynomial (σ ⊕ τ) R)
    (d : σ →₀ ℕ) (m : τ →₀ ℕ) :
    (((sumRingEquiv R σ τ p).coeff d).coeff m) =
      p.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (d, m)) := by
  change (AddMonoidAlgebra.mapDomainRingEquiv R
    Finsupp.sumFinsuppAddEquivProdFinsupp p).coeff (d, m) = _
  rw [AddMonoidAlgebra.coeff_mapDomainRingEquiv, Finsupp.equivMapDomain_apply]
  rfl

/-- A weighted sum of generic minors in one polynomial ring. The weights use
the right-hand variables and the generic matrix uses the left-hand variables. -/
noncomputable def flatWeightedGenericMinors {σ : Type*} (s : Finset α)
    (e : α → ι ↪ κ) (b : α → MvPolynomial σ R) : MvPolynomial ((ι × κ) ⊕ σ) R :=
  (sumRingEquiv R (ι × κ) σ).symm (∑ j ∈ s, C (b j) * genericMinor (e j))

/-- The combined monomial has coefficient equal to the signed coefficient of
the chosen weight. Its exponent records both the matching and the weight monomial. -/
theorem coeff_flatWeightedGenericMinors {σ : Type*} (s : Finset α)
    (e : α → ι ↪ κ) (b : α → MvPolynomial σ R)
    (he : Set.InjOn (fun a => Set.range (e a)) (↑s : Set α))
    {a : α} (ha : a ∈ s) (π : Equiv.Perm ι) (m : σ →₀ ℕ) :
    (flatWeightedGenericMinors s e b).coeff
        (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (matchingExponent (e a ∘ π), m)) =
      ((Equiv.Perm.sign π : ℤ) : R) * (b a).coeff m := by
  rw [← coeff_sumRingEquiv, flatWeightedGenericMinors, RingEquiv.apply_symm_apply,
    coeff_weighted_genericMinors s e b he ha π,
    ← map_intCast (C (R := R) (σ := σ)) (Equiv.Perm.sign π : ℤ), coeff_C_mul]

/-- If each weight is multiaffine, the same holds for the entire sum in the
combined variable type. -/
theorem degreeOf_flatWeightedGenericMinors_le_one {σ : Type*} (s : Finset α)
    (e : α → ι ↪ κ) (b : α → MvPolynomial σ R)
    (hb : ∀ j ∈ s, ∀ i, (b j).degreeOf i ≤ 1) (x : (ι × κ) ⊕ σ) :
    (flatWeightedGenericMinors s e b).degreeOf x ≤ 1 := by
  classical
  rw [degreeOf_le_iff]
  intro d hd
  let dm := Finsupp.sumFinsuppAddEquivProdFinsupp d
  have hn : (((sumRingEquiv R (ι × κ) σ (flatWeightedGenericMinors s e b)).coeff
      dm.1).coeff dm.2) ≠ 0 := by
    rw [coeff_sumRingEquiv]
    change (flatWeightedGenericMinors s e b).coeff
      (Finsupp.sumFinsuppAddEquivProdFinsupp.symm
        (Finsupp.sumFinsuppAddEquivProdFinsupp d)) ≠ 0
    rw [AddEquiv.symm_apply_apply]
    exact mem_support_iff.mp hd
  simp only [flatWeightedGenericMinors, RingEquiv.apply_symm_apply, genericMinor_eq_sum,
    mul_sum, coeff_sum, coeff_C_mul, coeff_monomial] at hn
  obtain ⟨j, hj, hjsum⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨π, _, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hjsum
  have hmatch : matchingExponent (e j ∘ π) = dm.1 := by
    by_contra hne
    exact hπ (by simp [hne])
  have hm : dm.2 ∈ (b j).support := by
    apply mem_support_iff.mpr
    intro hzero
    apply hπ
    simp only [hmatch, ite_true]
    rw [← map_intCast (C (R := R) (σ := σ)) (Equiv.Perm.sign π : ℤ),
      mul_comm (b j), coeff_C_mul, hzero, mul_zero]
  cases x with
  | inl p =>
    rcases p with ⟨i, c⟩
    rw [← Finsupp.fst_sumFinsuppAddEquivProdFinsupp, ← hmatch, matchingExponent_apply]
    split <;> decide
  | inr i =>
    rw [← Finsupp.snd_sumFinsuppAddEquivProdFinsupp]
    exact degreeOf_le_iff.mp (hb j hj i) _ hm

end D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Generic

end

section

set_option autoImplicit false

open scoped BigOperators
open Finset MvPolynomial

namespace D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Generic

variable {ι κ α σ R Γ : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [AddCommGroup Γ]

/-- Cauchy–Binet's generic parent factors are supported at exponent zero.
The intermediate block factors use only descendant variables. -/
noncomputable def gradedGenericSum (s : Finset α) (e : α → ι ↪ κ)
    (b : α → AddMonoidAlgebra (MvPolynomial σ R) Γ) :
    AddMonoidAlgebra (MvPolynomial ((ι × κ) ⊕ σ) R) Γ :=
  ∑ j ∈ s,
    AddMonoidAlgebra.single 0 (rename Sum.inl (genericMinor (e j))) *
      AddMonoidAlgebra.mapRingHom Γ (rename Sum.inr).toRingHom (b j)

private theorem sumRingEquiv_rename_inl_genericMinor (e : ι ↪ κ) :
    sumRingEquiv R (ι × κ) σ (rename Sum.inl (genericMinor (R := R) e)) =
      genericMinor (R := MvPolynomial σ R) e := by
  let f := (sumRingEquiv R (ι × κ) σ).toRingHom.comp
    (rename (R := R) (Sum.inl : (ι × κ) → (ι × κ) ⊕ σ)).toRingHom
  change f (genericMinor e) = _
  unfold genericMinor
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  simp [f]

omit [Fintype ι] [DecidableEq ι] in
private theorem sumRingEquiv_rename_inr (p : MvPolynomial σ R) :
    sumRingEquiv R (ι × κ) σ (rename Sum.inr p) = C p := by
  let f := (sumRingEquiv R (ι × κ) σ).toRingHom.comp
    (rename (R := R) (Sum.inr : σ → (ι × κ) ⊕ σ)).toRingHom
  have h : f = C := MvPolynomial.ringHom_ext
    (fun r => by simp [f]) (fun x => by simp [f])
  exact DFunLike.congr_fun h p

/-- Extracting an exponent commutes with forming the generic Cauchy–Binet sum. -/
theorem coeff_gradedGenericSum (s : Finset α) (e : α → ι ↪ κ)
    (b : α → AddMonoidAlgebra (MvPolynomial σ R) Γ) (g : Γ) :
    (gradedGenericSum s e b).coeff g = flatWeightedGenericMinors s e (fun j => (b j).coeff g) := by
  apply (sumRingEquiv R (ι × κ) σ).injective
  rw [flatWeightedGenericMinors, RingEquiv.apply_symm_apply, gradedGenericSum,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add,
    AddMonoidAlgebra.coeff_mapRingHom, map_mul, sumRingEquiv_rename_inl_genericMinor]
  change genericMinor (e j) * sumRingEquiv R (ι × κ) σ (rename Sum.inr ((b j).coeff g)) =
    C ((b j).coeff g) * genericMinor (e j)
  rw [sumRingEquiv_rename_inr, mul_comm]

variable [LinearOrder Γ]

/-- A minimum attained by one block weight survives generic mixing even if
other intermediate sets attain the same minimum. -/
theorem gradedGenericSum_leading (s : Finset α) (e : α → ι ↪ κ)
    (b : α → AddMonoidAlgebra (MvPolynomial σ R) Γ)
    (he : Set.InjOn (fun a => Set.range (e a)) (↑s : Set α))
    (g : Γ) (hlo : ∀ j ∈ s, ∀ a < g, (b j).coeff a = 0)
    (hdeg : ∀ j ∈ s, ∀ x, ((b j).coeff g).degreeOf x ≤ 1)
    {j : α} (hj : j ∈ s) (m : σ →₀ ℕ) (hm : ((b j).coeff g).coeff m = 1) :
    (∀ a < g, (gradedGenericSum s e b).coeff a = 0) ∧
      (∃ d : ((ι × κ) ⊕ σ) →₀ ℕ, ((gradedGenericSum s e b).coeff g).coeff d = 1) ∧
      (∀ x, ((gradedGenericSum s e b).coeff g).degreeOf x ≤ 1) := by
  constructor
  · intro a ha
    rw [coeff_gradedGenericSum, flatWeightedGenericMinors]
    have hzero :
        (∑ j ∈ s, C ((b j).coeff a) * genericMinor (e j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp [hlo j hj a ha]
    rw [hzero, map_zero]
  rw [coeff_gradedGenericSum]
  constructor
  · refine ⟨_, (coeff_flatWeightedGenericMinors s e _ he hj (1 : Equiv.Perm ι) m).trans ?_⟩
    simp [hm]
  · exact degreeOf_flatWeightedGenericMinors_le_one s e _ hdeg

end D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Generic

end

section

set_option autoImplicit false

open Finset MvPolynomial

namespace D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid

variable {R Γ σ : Type*} [CommRing R] [AddCommGroup Γ] [LinearOrder Γ]
variable {k N : ℕ}

noncomputable def gradedRename {V W : Type*} (f : V → W) :
    AddMonoidAlgebra (MvPolynomial V R) Γ →+* AddMonoidAlgebra (MvPolynomial W R) Γ :=
  AddMonoidAlgebra.mapRingHom Γ (rename f).toRingHom

omit [LinearOrder Γ] in
theorem gradedRename_comp {V W Z : Type*} (f : V → W) (g : W → Z)
    (p : AddMonoidAlgebra (MvPolynomial V R) Γ) :
    gradedRename g (gradedRename f p) = gradedRename (g ∘ f) p := by
  change (AddMonoidAlgebra.mapRingHom Γ (rename g).toRingHom).comp
    (AddMonoidAlgebra.mapRingHom Γ (rename f).toRingHom) p = _
  rw [← AddMonoidAlgebra.mapRingHom_comp]
  have h := congrArg AlgHom.toRingHom (rename_comp_rename (R := R) f g)
  change (rename (R := R) g).toRingHom.comp (rename f).toRingHom =
    (rename (g ∘ f)).toRingHom at h
  rw [h]
  rfl

theorem gradedRename_leading {V W : Type*} (e : V ↪ W)
    (p : AddMonoidAlgebra (MvPolynomial V R) Γ) (g : Γ)
    (h : Below p g ∧ (∃ m, (p.coeff g).coeff m = 1) ∧ (∀ x, (p.coeff g).degreeOf x ≤ 1)) :
    Below (gradedRename e p) g ∧
      (∃ m, ((gradedRename e p).coeff g).coeff m = 1) ∧
      (∀ x, ((gradedRename e p).coeff g).degreeOf x ≤ 1) := by
  classical
  obtain ⟨hlo, ⟨m, hm⟩, hdeg⟩ := h
  have hc (a : Γ) : (gradedRename e p).coeff a = rename e (p.coeff a) :=
    AddMonoidAlgebra.coeff_mapRingHom _ _ _
  refine ⟨?_, ⟨m.embDomain e, ?_⟩, ?_⟩
  · intro a ha
    rw [hc, hlo a ha, map_zero]
  · rwa [hc, coeff_rename_embDomain]
  · intro x
    rw [hc]
    by_cases hx : x ∈ (rename e (p.coeff g)).vars
    · obtain ⟨y, _, rfl⟩ := mem_vars_rename e _ hx
      rw [degreeOf_rename_of_injective e.injective]
      exact hdeg y
    · have hz : (rename e (p.coeff g)).degreeOf x = 0 :=
        not_not.mp fun hn => hx (mem_vars_iff_degreeOf_ne_zero.mpr hn)
      rw [hz]
      exact Nat.zero_le _

noncomputable def genericMatrix (R Γ : Type*) [CommRing R] [AddCommGroup Γ] (N : ℕ)
    (σ : Type*) :
    Matrix (Fin N) (Fin N) (AddMonoidAlgebra (MvPolynomial ((Fin N × Fin N) ⊕ σ) R) Γ) :=
  Matrix.of fun i j => AddMonoidAlgebra.single 0 (X (Sum.inl (i, j)))

private def rowVariables (u : Fin k ↪o Fin N) :
    ((Fin k × Fin N) ⊕ σ) ↪ ((Fin N × Fin N) ⊕ σ) :=
  (u.toEmbedding.prodMap (Function.Embedding.refl _)).sumMap (Function.Embedding.refl _)

omit [LinearOrder Γ] in
theorem genericMatrix_mul_minor
    (D : Matrix (Fin N) (Fin N) (AddMonoidAlgebra (MvPolynomial σ R) Γ))
    (u v : Fin k ↪o Fin N) :
    ((genericMatrix R Γ N σ * D.map (gradedRename Sum.inr)).submatrix u v).det =
      gradedRename (rowVariables u)
        (D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Generic.gradedGenericSum univ (fun j : Fin k ↪o Fin N => j.toEmbedding)
          (fun j => (D.submatrix j v).det)) := by
  classical
  rw [minor_mul_cauchy_binet, D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Generic.gradedGenericSum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul]
  congr 1
  · let f : MvPolynomial (Fin k × Fin N) R →+*
        AddMonoidAlgebra (MvPolynomial ((Fin N × Fin N) ⊕ σ) R) Γ :=
      (gradedRename (rowVariables u)).comp
        (AddMonoidAlgebra.singleZeroRingHom.comp (rename Sum.inl).toRingHom)
    change _ = f (D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Generic.genericMinor j.toEmbedding)
    unfold D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Generic.genericMinor
    rw [RingHom.map_det]
    congr 1
    apply Matrix.ext
    intro a b
    change AddMonoidAlgebra.single (0 : Γ) (X (Sum.inl (u a, j b))) =
      gradedRename (rowVariables u) (AddMonoidAlgebra.single 0 (rename Sum.inl (X (a, j b))))
    simp [gradedRename, rowVariables]
  · change _ = gradedRename (rowVariables u) (gradedRename Sum.inr (D.submatrix j v).det)
    rw [gradedRename_comp]
    exact ((gradedRename (R := R) (Γ := Γ) (Sum.inr : σ → (Fin N × Fin N) ⊕ σ)).map_det
      (D.submatrix j v)).symm

theorem genericMatrix_mul_leading
    (D : Matrix (Fin N) (Fin N) (AddMonoidAlgebra (MvPolynomial σ R) Γ))
    (u v : Fin k ↪o Fin N) (g : Γ)
    (hlo : ∀ j : Fin k ↪o Fin N, Below (D.submatrix j v).det g)
    (hdeg : ∀ (j : Fin k ↪o Fin N) x, ((D.submatrix j v).det.coeff g).degreeOf x ≤ 1)
    (hw : ∃ (j : Fin k ↪o Fin N) (m : σ →₀ ℕ), ((D.submatrix j v).det.coeff g).coeff m = 1) :
    let p := ((genericMatrix R Γ N σ * D.map (gradedRename Sum.inr)).submatrix u v).det
    Below p g ∧ (∃ m, (p.coeff g).coeff m = 1) ∧ (∀ x, (p.coeff g).degreeOf x ≤ 1) := by
  classical
  dsimp only
  rw [genericMatrix_mul_minor]
  apply gradedRename_leading
  obtain ⟨j, m, hm⟩ := hw
  apply D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Generic.gradedGenericSum_leading univ
    (fun j : Fin k ↪o Fin N => j.toEmbedding) (fun j => (D.submatrix j v).det) _ g
    (fun j _ => hlo j) (fun j _ => hdeg j) (mem_univ j) m hm
  intro a _ b _ hab
  apply Set.powersetCard.ofFinEmbEquiv.injective
  apply Subtype.ext
  ext x
  change x ∈ Set.powersetCard.ofFinEmbEquiv a ↔ x ∈ Set.powersetCard.ofFinEmbEquiv b
  rw [Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range,
    Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
  exact Iff.of_eq (congrArg (fun s : Set (Fin N) => x ∈ s) hab)

end D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid

end
