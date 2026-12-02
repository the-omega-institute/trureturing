/- GID: D5/S3/Zeros/Hecke/QuaternionHomInertia
   generality: G
   mirror-B: D5/B/S3/Zeros/Hecke/QuaternionHomInertia
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Nonsplit quaternion Hom decompositions preserve inertia Frobenius polynomials. -/

module

public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import D5.S3.Zeros.Hecke.DihedralHomInertia
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.Tactic.FinCases

/-! Cocycle-scaled quaternion Hom coordinates on actual inertia invariants. -/

public section

namespace D5.S3.Zeros.Hecke.QuaternionHomInertia

open DihedralHomInertia

noncomputable section

private abbrev V (k : Type*) := Fin 2 → k

variable {k : Type*} [Field k] {n : ℕ}

private theorem half_add_half : (n : ZMod (2 * n)) + n = 0 := by
  calc
    (n : ZMod (2 * n)) + n = ((2 * n : ℕ) : ZMod (2 * n)) := by
      push_cast
      ring
    _ = 0 := by simp

private abbrev half (χ : Multiplicative (ZMod (2 * n)) →* kˣ) : kˣ :=
  χ (Multiplicative.ofAdd (n : ZMod (2 * n)))

private theorem half_inv (χ : Multiplicative (ZMod (2 * n)) →* kˣ) :
    (half χ)⁻¹ = half χ := by
  have h : -(n : ZMod (2 * n)) = n := neg_eq_iff_add_eq_zero.mpr half_add_half
  change (χ (Multiplicative.ofAdd (n : ZMod (2 * n))))⁻¹ = _
  rw [← map_inv, ← ofAdd_neg, h]

private theorem half_coe_inv (χ : Multiplicative (ZMod (2 * n)) →* kˣ) :
    (half χ : k)⁻¹ = (half χ : k) := by
  simpa only [Units.val_inv_eq_inv_val] using
    congrArg (fun u : kˣ => (u : k)) (half_inv χ)

private theorem half_coe_mul (χ : Multiplicative (ZMod (2 * n)) →* kˣ) (x : k) :
    (half χ : k) * ((half χ : k) * x) = x := by
  calc
    _ = (half χ : k) * ((half χ : k)⁻¹ * x) := by rw [half_coe_inv]
    _ = x := by simp

private def actionMatrix (χ : Multiplicative (ZMod (2 * n)) →* kˣ) :
    QuaternionGroup n → Matrix (Fin 2) (Fin 2) k
  | .a i => !![(χ (Multiplicative.ofAdd i) : k), 0;
      0, (χ (Multiplicative.ofAdd (-i)) : k)]
  | .xa i => !![0, (half χ : k) * (χ (Multiplicative.ofAdd (-i)) : k);
      (χ (Multiplicative.ofAdd i) : k), 0]

set_option maxHeartbeats 800000 in
-- Coordinate normalization includes the cyclic characters and all four constructor products.
private theorem actionMatrix_mul (χ : Multiplicative (ZMod (2 * n)) →* kˣ)
    (g h : QuaternionGroup n) : actionMatrix χ (g * h) = actionMatrix χ g * actionMatrix χ h := by
  have hχ := half_coe_inv χ
  simp only [half] at hχ
  cases g <;> cases h <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [actionMatrix, Matrix.mul_apply, Fin.sum_univ_two, ofAdd_add,
      ofAdd_neg, sub_eq_add_neg, half, hχ, mul_comm, mul_left_comm, mul_assoc]

/-- The two-dimensional quaternion action with its actual square parameter. -/
def quaternionRepresentation (χ : Multiplicative (ZMod (2 * n)) →* kˣ) :
    Representation k (QuaternionGroup n) (Fin 2 → k) where
  toFun g := (actionMatrix χ g).toLin'
  map_one' := by
    change (actionMatrix χ (QuaternionGroup.a 0)).toLin' = LinearMap.id
    have h : actionMatrix χ (QuaternionGroup.a 0) = 1 := by
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [actionMatrix]
    rw [h, Matrix.toLin'_one]
  map_mul' g h := by
    rw [actionMatrix_mul, Matrix.toLin'_mul]
    rfl

private def matrixEntries (d : kˣ) : Matrix (Fin 2) (Fin 2) k ≃ₗ[k] (V k × V k) where
  toFun X := (![X 0 0, X 1 1], ![X 0 1, (d : k) * X 1 0])
  invFun x := !![x.1 0, x.2 0; ((d⁻¹ : kˣ) : k) * x.2 1, x.1 1]
  left_inv X := by ext i j <;> fin_cases i <;> fin_cases j <;> simp
  right_inv x := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> simp [mul_assoc]
  map_add' X Y := by ext i <;> fin_cases i <;> simp [mul_add]
  map_smul' c X := by ext i <;> fin_cases i <;> simp [mul_left_comm]

private def homEntries (ψ : Multiplicative (ZMod (2 * n)) →* kˣ) :
    Module.End k (V k) ≃ₗ[k] (V k × V k) :=
  LinearMap.toMatrix'.trans (matrixEntries (half ψ))

set_option maxHeartbeats 800000 in
-- Normalize both matrix products before extracting the four coordinates.
private theorem matrix_entries_rotation
    (χ ψ : Multiplicative (ZMod (2 * n)) →* kˣ) (i : ZMod (2 * n))
    (X : Matrix (Fin 2) (Fin 2) k) :
    matrixEntries (half ψ) (actionMatrix χ (.a i) * X * actionMatrix ψ (QuaternionGroup.a i)⁻¹) =
      ((actionMatrix (χ / ψ) (.a i)).mulVec (matrixEntries (half ψ) X).1,
        (actionMatrix (χ * ψ) (.a i)).mulVec (matrixEntries (half ψ) X).2) := by
  change matrixEntries (half ψ)
    (actionMatrix χ (.a i) * X * actionMatrix ψ (.a (-i))) = _
  conv_lhs =>
    rw [Matrix.eta_fin_two X]
    simp only [actionMatrix, Matrix.mul_fin_two]
  apply Prod.ext <;> funext j <;> fin_cases j <;>
    simp [matrixEntries, actionMatrix, Matrix.mul_fin_two, Matrix.mulVec, Matrix.vecMul,
      dotProduct, Fin.sum_univ_two, ofAdd_neg, div_eq_mul_inv,
      mul_comm, mul_left_comm, mul_assoc]

set_option maxHeartbeats 800000 in
private theorem matrix_entries_reflection
    (χ ψ : Multiplicative (ZMod (2 * n)) →* kˣ) (i : ZMod (2 * n))
    (X : Matrix (Fin 2) (Fin 2) k) :
    matrixEntries (half ψ) (actionMatrix χ (.xa i) * X * actionMatrix ψ (QuaternionGroup.xa i)⁻¹) =
      ((actionMatrix (χ / ψ) (.xa i)).mulVec (matrixEntries (half ψ) X).1,
        (actionMatrix (χ * ψ) (.xa i)).mulVec (matrixEntries (half ψ) X).2) := by
  have hinv : actionMatrix ψ (QuaternionGroup.xa i)⁻¹ =
      !![0, (ψ (Multiplicative.ofAdd (-i)) : k);
        (half ψ : k) * (ψ (Multiplicative.ofAdd i) : k), 0] := by
    change actionMatrix ψ (.xa ((n : ZMod (2 * n)) + i)) = _
    ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [actionMatrix, half, ofAdd_add, ofAdd_neg,
        mul_comm, mul_left_comm, mul_assoc]
    all_goals
      calc
        _ = ((ψ (Multiplicative.ofAdd (n : ZMod (2 * n))) : k) *
            (ψ (Multiplicative.ofAdd (n : ZMod (2 * n))) : k)⁻¹) *
              (ψ (Multiplicative.ofAdd i) : k)⁻¹ := by ring
        _ = _ := by simp
  rw [hinv]
  have hsq : (ψ (Multiplicative.ofAdd (n : ZMod (2 * n))) : k) ^ 2 = 1 := by
    simpa [half, pow_two] using half_coe_mul ψ (1 : k)
  have hi := half_coe_inv ψ
  simp only [half] at hi
  conv_lhs =>
    rw [Matrix.eta_fin_two X]
    simp only [actionMatrix, Matrix.mul_fin_two]
  apply Prod.ext <;> funext j <;> fin_cases j <;>
    simp [matrixEntries, actionMatrix, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, ofAdd_neg, div_eq_mul_inv, half]
  all_goals try simp only [hi]
  all_goals try ring_nf
  all_goals try simp only [hsq, one_mul]
  all_goals first | rfl | ring

private theorem matrix_entries_intertwine
    (χ ψ : Multiplicative (ZMod (2 * n)) →* kˣ) (g : QuaternionGroup n)
    (X : Matrix (Fin 2) (Fin 2) k) :
    matrixEntries (half ψ) (actionMatrix χ g * X * actionMatrix ψ g⁻¹) =
      ((actionMatrix (χ / ψ) g).mulVec (matrixEntries (half ψ) X).1,
        (actionMatrix (χ * ψ) g).mulVec (matrixEntries (half ψ) X).2) := by
  cases g with
  | a i => exact matrix_entries_rotation χ ψ i X
  | xa i => exact matrix_entries_reflection χ ψ i X

private theorem entries_intertwine
    (χ ψ : Multiplicative (ZMod (2 * n)) →* kˣ) (g : QuaternionGroup n)
    (X : Module.End k (V k)) :
    (homEntries ψ) ((Representation.linHom (quaternionRepresentation ψ)
      (quaternionRepresentation χ)) g X) =
      ((quaternionRepresentation (χ / ψ)).prod (quaternionRepresentation (χ * ψ))) g
        ((homEntries ψ) X) := by
  change matrixEntries (half ψ) (LinearMap.toMatrix'
      ((actionMatrix χ g).toLin'.comp (X.comp (actionMatrix ψ g⁻¹).toLin'))) =
    ((actionMatrix (χ / ψ) g).mulVec (matrixEntries (half ψ) (LinearMap.toMatrix' X)).1,
      (actionMatrix (χ * ψ) g).mulVec (matrixEntries (half ψ) (LinearMap.toMatrix' X)).2)
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp,
    LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_toLin', ← Matrix.mul_assoc]
  exact matrix_entries_intertwine χ ψ g (LinearMap.toMatrix' X)

private abbrev fixed {G H W : Type*} [Group G] [Group H]
    [AddCommGroup W] [Module k W] (ρ : Representation k H W)
    (π : G →* H) (I : Subgroup G) :=
  Representation.invariants ((ρ.comp π).comp I.subtype)

private def inertiaEntries {G : Type*} [Group G]
    (χ ψ : Multiplicative (ZMod (2 * n)) →* kˣ)
    (π : G →* QuaternionGroup n) (I : Subgroup G) :
    fixed (Representation.linHom (quaternionRepresentation ψ)
      (quaternionRepresentation χ)) π I ≃ₗ[k]
      (fixed (quaternionRepresentation (χ / ψ)) π I ×
        fixed (quaternionRepresentation (χ * ψ)) π I) where
  toFun X :=
    (⟨((homEntries ψ) (X : Module.End k (V k))).1, fun i => by
        have h := congrArg (homEntries ψ) (X.property i)
        change (homEntries ψ) ((Representation.linHom (quaternionRepresentation ψ)
          (quaternionRepresentation χ)) (π (i : G)) (X : Module.End k (V k))) =
          (homEntries ψ) (X : Module.End k (V k)) at h
        rw [entries_intertwine] at h
        exact congrArg Prod.fst h⟩,
      ⟨((homEntries ψ) (X : Module.End k (V k))).2, fun i => by
        have h := congrArg (homEntries ψ) (X.property i)
        change (homEntries ψ) ((Representation.linHom (quaternionRepresentation ψ)
          (quaternionRepresentation χ)) (π (i : G)) (X : Module.End k (V k))) =
          (homEntries ψ) (X : Module.End k (V k)) at h
        rw [entries_intertwine] at h
        exact congrArg Prod.snd h⟩)
  invFun x := ⟨(homEntries ψ).symm ((x.1 : V k), (x.2 : V k)), fun i => by
    apply (homEntries ψ).injective
    change (homEntries ψ) ((Representation.linHom (quaternionRepresentation ψ)
      (quaternionRepresentation χ)) (π (i : G))
      ((homEntries ψ).symm ((x.1 : V k), (x.2 : V k)))) =
      (homEntries ψ) ((homEntries ψ).symm ((x.1 : V k), (x.2 : V k)))
    rw [entries_intertwine, (homEntries ψ).apply_symm_apply]
    exact Prod.ext (x.1.property i) (x.2.property i)⟩
  left_inv X := Subtype.ext ((homEntries ψ).symm_apply_apply (X : Module.End k (V k)))
  right_inv x := by
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst ((homEntries ψ).apply_symm_apply ((x.1 : V k), (x.2 : V k)))
    · exact congrArg Prod.snd ((homEntries ψ).apply_symm_apply ((x.1 : V k), (x.2 : V k)))
  map_add' X Y := by
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst ((homEntries ψ).map_add (X : Module.End k (V k)) Y)
    · exact congrArg Prod.snd ((homEntries ψ).map_add (X : Module.End k (V k)) Y)
  map_smul' c X := by
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst ((homEntries ψ).map_smul c (X : Module.End k (V k)))
    · exact congrArg Prod.snd ((homEntries ψ).map_smul c (X : Module.End k (V k)))

/-- The actual quaternion Hom invariants retain both cocycle-correct factors. -/
theorem inertia_hom_charpoly {G : Type*} [Group G]
    (χ ψ : Multiplicative (ZMod (2 * n)) →* kˣ)
    (π : G →* QuaternionGroup n) (I : Subgroup G) (φ : G)
    (hφ : π φ ∈ Subgroup.normalizer (I.map π : Set (QuaternionGroup n))) :
    (inertiaFrobenius
      (Representation.linHom (quaternionRepresentation ψ) (quaternionRepresentation χ))
      π I φ hφ).charpoly =
      (inertiaFrobenius (quaternionRepresentation (χ / ψ)) π I φ hφ).charpoly *
      (inertiaFrobenius (quaternionRepresentation (χ * ψ)) π I φ hφ).charpoly := by
  let e := inertiaEntries χ ψ π I
  have hint (X : fixed
      (Representation.linHom (quaternionRepresentation ψ) (quaternionRepresentation χ)) π I) :
      e (inertiaFrobenius
        (Representation.linHom (quaternionRepresentation ψ) (quaternionRepresentation χ))
        π I φ hφ X) =
      (inertiaFrobenius (quaternionRepresentation (χ / ψ)) π I φ hφ).prodMap
        (inertiaFrobenius (quaternionRepresentation (χ * ψ)) π I φ hφ) (e X) := by
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst (entries_intertwine χ ψ (π φ) (X : Module.End k (V k)))
    · exact congrArg Prod.snd (entries_intertwine χ ψ (π φ) (X : Module.End k (V k)))
  have hconj : e.conj (inertiaFrobenius
      (Representation.linHom (quaternionRepresentation ψ) (quaternionRepresentation χ))
      π I φ hφ) =
      (inertiaFrobenius (quaternionRepresentation (χ / ψ)) π I φ hφ).prodMap
        (inertiaFrobenius (quaternionRepresentation (χ * ψ)) π I φ hφ) := by
    apply LinearMap.ext
    intro x
    change e (inertiaFrobenius
      (Representation.linHom (quaternionRepresentation ψ) (quaternionRepresentation χ))
      π I φ hφ (e.symm x)) = _
    rw [hint, e.apply_symm_apply]
  rw [← LinearMap.charpoly_prodMap, ← hconj, e.charpoly_conj]

#print axioms inertia_hom_charpoly

end
end D5.S3.Zeros.Hecke.QuaternionHomInertia
