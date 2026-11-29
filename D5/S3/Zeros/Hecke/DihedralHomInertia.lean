/- GID: D5/S3/Zeros/Hecke/DihedralHomInertia
   generality: G
   mirror-B: D5/B/S3/Zeros/Hecke/DihedralHomInertia
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Dihedral Hom decompositions preserve inertia Frobenius polynomials. -/

module

public import OmegaBuild.Commands
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.Tactic.FinCases

/-! The entry decomposition of a dihedral Hom representation on actual inertia invariants. -/

compile_only_with_mathlib

public section

namespace D5.S3.Zeros.Hecke.DihedralHomInertia

noncomputable section

private abbrev V (k : Type*) := Fin 2 → k

variable {k : Type*} [Field k] {m : ℕ}

private def actionMatrix (χ : Multiplicative (ZMod m) →* kˣ) :
    DihedralGroup m → Matrix (Fin 2) (Fin 2) k
  | .r i => !![(χ (Multiplicative.ofAdd i) : k), 0;
      0, (χ (Multiplicative.ofAdd (-i)) : k)]
  | .sr i => !![0, (χ (Multiplicative.ofAdd (-i)) : k);
      (χ (Multiplicative.ofAdd i) : k), 0]

private theorem actionMatrix_mul (χ : Multiplicative (ZMod m) →* kˣ)
    (g h : DihedralGroup m) : actionMatrix χ (g * h) = actionMatrix χ g * actionMatrix χ h := by
  cases g <;> cases h <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [actionMatrix, Matrix.mul_apply, Fin.sum_univ_two, ofAdd_add,
      ofAdd_sub, ofAdd_neg, sub_eq_add_neg,
      mul_comm, mul_left_comm, mul_assoc]

/-- The two-dimensional dihedral action induced by a cyclic unit character. -/
def dihedralRepresentation (χ : Multiplicative (ZMod m) →* kˣ) :
    Representation k (DihedralGroup m) (Fin 2 → k) where
  toFun g := (actionMatrix χ g).toLin'
  map_one' := by
    change (actionMatrix χ (DihedralGroup.r 0)).toLin' = LinearMap.id
    have h : actionMatrix χ (DihedralGroup.r 0) = 1 := by
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [actionMatrix]
    rw [h, Matrix.toLin'_one]
  map_mul' g h := by
    rw [actionMatrix_mul, Matrix.toLin'_mul]
    rfl

private def matrixEntries : Matrix (Fin 2) (Fin 2) k ≃ₗ[k] (V k × V k) where
  toFun X := (![X 0 0, X 1 1], ![X 0 1, X 1 0])
  invFun x := !![x.1 0, x.2 0; x.2 1, x.1 1]
  left_inv X := by ext i j <;> fin_cases i <;> fin_cases j <;> rfl
  right_inv x := by ext i <;> fin_cases i <;> rfl
  map_add' X Y := by ext i <;> fin_cases i <;> rfl
  map_smul' c X := by ext i <;> fin_cases i <;> rfl

private def homEntries : Module.End k (V k) ≃ₗ[k] (V k × V k) :=
  LinearMap.toMatrix'.trans matrixEntries

private theorem matrix_entries_rotation
    (χ ψ : Multiplicative (ZMod m) →* kˣ) (i : ZMod m)
    (X : Matrix (Fin 2) (Fin 2) k) :
    matrixEntries (actionMatrix χ (.r i) * X * actionMatrix ψ (DihedralGroup.r i)⁻¹) =
      ((actionMatrix (χ / ψ) (.r i)).mulVec (matrixEntries X).1,
        (actionMatrix (χ * ψ) (.r i)).mulVec (matrixEntries X).2) := by
  apply Prod.ext <;> funext j <;> fin_cases j <;>
    simp [matrixEntries, actionMatrix, Matrix.mul_apply, Matrix.mulVec, Matrix.vecMul,
      dotProduct, Fin.sum_univ_two, ofAdd_neg, div_eq_mul_inv,
      mul_comm, mul_left_comm, mul_assoc]

private theorem matrix_entries_reflection
    (χ ψ : Multiplicative (ZMod m) →* kˣ) (i : ZMod m)
    (X : Matrix (Fin 2) (Fin 2) k) :
    matrixEntries (actionMatrix χ (.sr i) * X * actionMatrix ψ (DihedralGroup.sr i)⁻¹) =
      ((actionMatrix (χ / ψ) (.sr i)).mulVec (matrixEntries X).1,
        (actionMatrix (χ * ψ) (.sr i)).mulVec (matrixEntries X).2) := by
  apply Prod.ext <;> funext j <;> fin_cases j <;>
    simp [matrixEntries, actionMatrix, Matrix.mul_apply, Matrix.mulVec, Matrix.vecMul,
      dotProduct, Fin.sum_univ_two, ofAdd_neg, div_eq_mul_inv,
      mul_comm, mul_left_comm, mul_assoc]

private theorem matrix_entries_intertwine
    (χ ψ : Multiplicative (ZMod m) →* kˣ) (g : DihedralGroup m)
    (X : Matrix (Fin 2) (Fin 2) k) :
    matrixEntries (actionMatrix χ g * X * actionMatrix ψ g⁻¹) =
      ((actionMatrix (χ / ψ) g).mulVec (matrixEntries X).1,
        (actionMatrix (χ * ψ) g).mulVec (matrixEntries X).2) := by
  cases g with
  | r i => exact matrix_entries_rotation χ ψ i X
  | sr i => exact matrix_entries_reflection χ ψ i X

private theorem entries_intertwine
    (χ ψ : Multiplicative (ZMod m) →* kˣ) (g : DihedralGroup m)
    (X : Module.End k (V k)) :
    homEntries ((Representation.linHom (dihedralRepresentation ψ)
      (dihedralRepresentation χ)) g X) =
      ((dihedralRepresentation (χ / ψ)).prod (dihedralRepresentation (χ * ψ))) g
        (homEntries X) := by
  change matrixEntries (LinearMap.toMatrix'
      ((actionMatrix χ g).toLin'.comp (X.comp (actionMatrix ψ g⁻¹).toLin'))) =
    ((actionMatrix (χ / ψ) g).mulVec (matrixEntries (LinearMap.toMatrix' X)).1,
      (actionMatrix (χ * ψ) g).mulVec (matrixEntries (LinearMap.toMatrix' X)).2)
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp,
    LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_toLin', ← Matrix.mul_assoc]
  exact matrix_entries_intertwine χ ψ g (LinearMap.toMatrix' X)

/-- Frobenius acts on actual inertia invariants when it normalizes the inertia image. -/
def inertiaFrobenius {G H W : Type*} [Group G] [Group H]
    [AddCommGroup W] [Module k W] (ρ : Representation k H W)
    (π : G →* H) (I : Subgroup G) (φ : G)
    (hφ : π φ ∈ Subgroup.normalizer (I.map π : Set H)) :
    Module.End k (Representation.invariants ((ρ.comp π).comp I.subtype)) :=
  (ρ (π φ)).restrict fun v hv i => by
    have hpi : π (i : G) ∈ I.map π := ⟨i, i.property, rfl⟩
    have hi : (π φ)⁻¹ * π (i : G) * π φ ∈ I.map π :=
      ((Subgroup.mem_normalizer_iff''.mp hφ) _).mp hpi
    rcases hi with ⟨j, hj, hjπ⟩
    have hfix := hv ⟨j, hj⟩
    change ρ (π j) v = v at hfix
    rw [hjπ] at hfix
    change ρ (π (i : G)) (ρ (π φ) v) = ρ (π φ) v
    calc
      ρ (π (i : G)) (ρ (π φ) v) = ρ (π (i : G) * π φ) v := by rw [map_mul]; rfl
      _ = ρ (π φ * ((π φ)⁻¹ * π (i : G) * π φ)) v := by simp [← mul_assoc]
      _ = ρ (π φ) (ρ ((π φ)⁻¹ * π (i : G) * π φ) v) := by rw [map_mul]; rfl
      _ = ρ (π φ) v := by rw [hfix]

private abbrev fixed {G H W : Type*} [Group G] [Group H]
    [AddCommGroup W] [Module k W] (ρ : Representation k H W)
    (π : G →* H) (I : Subgroup G) :=
  Representation.invariants ((ρ.comp π).comp I.subtype)

private def inertiaEntries {G : Type*} [Group G]
    (χ ψ : Multiplicative (ZMod m) →* kˣ)
    (π : G →* DihedralGroup m) (I : Subgroup G) :
    fixed (Representation.linHom (dihedralRepresentation ψ) (dihedralRepresentation χ)) π I ≃ₗ[k]
      (fixed (dihedralRepresentation (χ / ψ)) π I ×
        fixed (dihedralRepresentation (χ * ψ)) π I) where
  toFun X :=
    (⟨(homEntries (X : Module.End k (V k))).1, fun i => by
        have h := congrArg homEntries (X.property i)
        change homEntries ((Representation.linHom (dihedralRepresentation ψ)
          (dihedralRepresentation χ)) (π (i : G)) (X : Module.End k (V k))) =
          homEntries (X : Module.End k (V k)) at h
        rw [entries_intertwine] at h
        exact congrArg Prod.fst h⟩,
      ⟨(homEntries (X : Module.End k (V k))).2, fun i => by
        have h := congrArg homEntries (X.property i)
        change homEntries ((Representation.linHom (dihedralRepresentation ψ)
          (dihedralRepresentation χ)) (π (i : G)) (X : Module.End k (V k))) =
          homEntries (X : Module.End k (V k)) at h
        rw [entries_intertwine] at h
        exact congrArg Prod.snd h⟩)
  invFun x := ⟨homEntries.symm ((x.1 : V k), (x.2 : V k)), fun i => by
    apply homEntries.injective
    change homEntries ((Representation.linHom (dihedralRepresentation ψ)
      (dihedralRepresentation χ)) (π (i : G))
      (homEntries.symm ((x.1 : V k), (x.2 : V k)))) =
      homEntries (homEntries.symm ((x.1 : V k), (x.2 : V k)))
    rw [entries_intertwine, homEntries.apply_symm_apply]
    exact Prod.ext (x.1.property i) (x.2.property i)⟩
  left_inv X := Subtype.ext (homEntries.symm_apply_apply (X : Module.End k (V k)))
  right_inv x := by
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst (homEntries.apply_symm_apply ((x.1 : V k), (x.2 : V k)))
    · exact congrArg Prod.snd (homEntries.apply_symm_apply ((x.1 : V k), (x.2 : V k)))
  map_add' X Y := by
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst (homEntries.map_add (X : Module.End k (V k)) Y)
    · exact congrArg Prod.snd (homEntries.map_add (X : Module.End k (V k)) Y)
  map_smul' c X := by
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst (homEntries.map_smul c (X : Module.End k (V k)))
    · exact congrArg Prod.snd (homEntries.map_smul c (X : Module.End k (V k)))

/-- The actual dihedral Hom invariants have the full product Frobenius polynomial. -/
theorem inertia_hom_charpoly {G : Type*} [Group G]
    (χ ψ : Multiplicative (ZMod m) →* kˣ)
    (π : G →* DihedralGroup m) (I : Subgroup G) (φ : G)
    (hφ : π φ ∈ Subgroup.normalizer (I.map π : Set (DihedralGroup m))) :
    (inertiaFrobenius
      (Representation.linHom (dihedralRepresentation ψ) (dihedralRepresentation χ))
      π I φ hφ).charpoly =
      (inertiaFrobenius (dihedralRepresentation (χ / ψ)) π I φ hφ).charpoly *
      (inertiaFrobenius (dihedralRepresentation (χ * ψ)) π I φ hφ).charpoly := by
  let e := inertiaEntries χ ψ π I
  have hconj : e.conj (inertiaFrobenius
      (Representation.linHom (dihedralRepresentation ψ) (dihedralRepresentation χ))
      π I φ hφ) =
      (inertiaFrobenius (dihedralRepresentation (χ / ψ)) π I φ hφ).prodMap
        (inertiaFrobenius (dihedralRepresentation (χ * ψ)) π I φ hφ) := by
    apply LinearMap.ext
    intro x
    apply Prod.ext <;> apply Subtype.ext
    · change (homEntries
          ((Representation.linHom (dihedralRepresentation ψ) (dihedralRepresentation χ))
            (π φ) (homEntries.symm ((x.1 : V k), (x.2 : V k))))).1 = _
      rw [entries_intertwine, homEntries.apply_symm_apply]
      rfl
    · change (homEntries
          ((Representation.linHom (dihedralRepresentation ψ) (dihedralRepresentation χ))
            (π φ) (homEntries.symm ((x.1 : V k), (x.2 : V k))))).2 = _
      rw [entries_intertwine, homEntries.apply_symm_apply]
      rfl
  rw [← LinearMap.charpoly_prodMap, ← hconj, e.charpoly_conj]

#print axioms inertia_hom_charpoly

end
end D5.S3.Zeros.Hecke.DihedralHomInertia
