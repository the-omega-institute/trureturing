/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/HeredityGraphRefutation
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/HeredityGraphRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/QuadraticForms/EvolutionAlgebras/HeredityGraphRefutation.claim; result=D5/S3/QuadraticForms/EvolutionAlgebras/HeredityGraphRefutation.result; claim=D5/S3/QuadraticForms/EvolutionAlgebras/HeredityGraphRefutation.claim
   digest: Two rational evolution algebras with the same presented digraph have different heredity status. -/

import D5.S3.QuadraticForms.EvolutionAlgebras.DirectSumHeredityRefutation
import D5.S3.QuadraticForms.EvolutionAlgebras.DegenerateGraphBalanceRefutation
import Mathlib.LinearAlgebra.QuadraticForm.Basic

set_option autoImplicit false

namespace D5.S3.QuadraticForms.EvolutionAlgebras.HeredityGraphRefutation

open DerivationAnnihilatorObstruction (IsEvolutionAlgebra)
open DirectSumHeredityRefutation (Hereditary inheritedProduct)
open DegenerateGraphBalanceRefutation (associatedGraph)

private abbrev Space := Fin 3 → ℚ

private def dot : LinearMap.BilinForm ℚ Space where
  toFun x :=
    { toFun := fun y => x 0 * y 0 + x 1 * y 1 + x 2 * y 2
      map_add' := by intros; simp only [Pi.add_apply]; ring
      map_smul' := by intros; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' := by
    intros x y
    apply LinearMap.ext
    intro z
    dsimp
    ring
  map_smul' := by
    intros c x
    apply LinearMap.ext
    intro z
    dsimp
    ring

private theorem dot_symm : LinearMap.IsSymm dot := by
  constructor
  intro x y
  change x 0 * y 0 + x 1 * y 1 + x 2 * y 2 =
    y 0 * x 0 + y 1 * x 1 + y 2 * x 2
  ring

private def oneVec : Space := fun _ => 1

private noncomputable def algebraA : Space →ₗ[ℚ] Space →ₗ[ℚ] Space :=
  dot.compr₂ ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight oneVec)

private def coordinateProjection (i : Fin 3) : Space →ₗ[ℚ] ℚ :=
  LinearMap.proj i

private def columnMap : Space →ₗ[ℚ] Space :=
  LinearMap.pi ![
    (-3 : ℚ) • coordinateProjection 0 + (4 : ℚ) • coordinateProjection 1 +
      (8 : ℚ) • coordinateProjection 2,
    coordinateProjection 0 - coordinateProjection 1 - (3 : ℚ) • coordinateProjection 2,
    (2 : ℚ) • coordinateProjection 0 - (3 : ℚ) • coordinateProjection 1 -
      (5 : ℚ) • coordinateProjection 2]

private noncomputable def algebraB : Space →ₗ[ℚ] Space →ₗ[ℚ] Space :=
  (LinearMap.mul ℚ Space).compr₂ columnMap

private theorem algebraB_coord₀ (x y : Space) :
    algebraB x y 0 = -3 * (x 0 * y 0) + 4 * (x 1 * y 1) + 8 * (x 2 * y 2) := rfl

private theorem algebraB_coord₁ (x y : Space) :
    algebraB x y 1 = x 0 * y 0 - x 1 * y 1 - 3 * (x 2 * y 2) := rfl

private theorem algebraB_coord₂ (x y : Space) :
    algebraB x y 2 = 2 * (x 0 * y 0) - 3 * (x 1 * y 1) - 5 * (x 2 * y 2) := rfl

private theorem algebraA_comm (x y : Space) : algebraA x y = algebraA y x := by
  change dot x y • oneVec = dot y x • oneVec
  exact congrArg (fun c : ℚ => c • oneVec) (by simpa using dot_symm.eq x y)

private theorem algebraA_natural (i j : Fin 3) (hij : i ≠ j) :
    algebraA (Pi.basisFun ℚ (Fin 3) i) (Pi.basisFun ℚ (Fin 3) j) = 0 := by
  change dot (Pi.basisFun ℚ (Fin 3) i) (Pi.basisFun ℚ (Fin 3) j) • oneVec = 0
  fin_cases i <;> fin_cases j <;> simp_all [dot, Pi.basisFun_apply]

private theorem algebraB_natural (i j : Fin 3) (hij : i ≠ j) :
    algebraB (Pi.basisFun ℚ (Fin 3) i) (Pi.basisFun ℚ (Fin 3) j) = 0 := by
  have h : Pi.basisFun ℚ (Fin 3) i * Pi.basisFun ℚ (Fin 3) j = 0 := by
    funext t
    by_cases ht : t = i
    · subst t
      simp [Pi.mul_apply, Pi.basisFun_apply, hij]
    · simp [Pi.mul_apply, Pi.basisFun_apply, Pi.single_apply, ht]
  change columnMap (Pi.basisFun ℚ (Fin 3) i * Pi.basisFun ℚ (Fin 3) j) = 0
  rw [h, map_zero]

private theorem algebraA_evolution : IsEvolutionAlgebra algebraA :=
  ⟨algebraA_comm, Fin 3, Pi.basisFun ℚ (Fin 3), algebraA_natural⟩

private theorem algebraB_evolution : IsEvolutionAlgebra algebraB := by
  refine ⟨?_, Fin 3, Pi.basisFun ℚ (Fin 3), algebraB_natural⟩
  intro x y
  change columnMap (x * y) = columnMap (y * x)
  rw [mul_comm]

private def completeGraph : Digraph (Fin 3) where
  Adj _ _ := True

private theorem algebraA_graph :
    associatedGraph algebraA (Pi.basisFun ℚ (Fin 3)) = completeGraph := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [associatedGraph, completeGraph, algebraA, dot, oneVec,
      Pi.basisFun_apply, Pi.basisFun_repr, Pi.single_apply, Pi.smul_apply, smul_eq_mul]

private theorem algebraB_graph :
    associatedGraph algebraB (Pi.basisFun ℚ (Fin 3)) = completeGraph := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [associatedGraph, completeGraph, algebraB_coord₀, algebraB_coord₁, algebraB_coord₂,
      Pi.single_apply]

private theorem inheritedProduct_val (μ : Space →ₗ[ℚ] Space →ₗ[ℚ] Space)
    (S : Submodule ℚ Space) (closed : ∀ (x y : Space), x ∈ S → y ∈ S → μ x y ∈ S)
    (x y : S) : (inheritedProduct μ S closed x y).val = μ x.val y.val := by
  exact LinearMap.codRestrict₂_apply (μ.domRestrict₁₂ S S) S.subtype
    Subtype.val_injective
    (fun a b => ⟨⟨μ a.val b.val, closed a.val b.val a.property b.property⟩, rfl⟩) x y

private theorem algebraA_hereditary : Hereditary algebraA := by
  let : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  classical
  intro S closed
  let restricted := dot.domRestrict₁₂ S S
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (dot_symm.domRestrict S : LinearMap.IsSymm restricted)
  refine ⟨?_, Fin (Module.finrank ℚ S), b, ?_⟩
  · intro x y
    apply Subtype.ext
    rw [inheritedProduct_val, inheritedProduct_val]
    exact algebraA_comm x.val y.val
  · intro i j hij
    apply Subtype.ext
    rw [inheritedProduct_val]
    change restricted (b i) (b j) • oneVec = 0
    rw [hb hij, zero_smul]

private def plane : Submodule ℚ Space where
  carrier := {x | x 0 + x 1 + x 2 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change x 0 + x 1 + x 2 = 0 at hx
    change y 0 + y 1 + y 2 = 0 at hy
    change (x 0 + y 0) + (x 1 + y 1) + (x 2 + y 2) = 0
    linear_combination hx + hy
  smul_mem' := by
    intro c x hx
    change x 0 + x 1 + x 2 = 0 at hx
    change c * x 0 + c * x 1 + c * x 2 = 0
    rw [← mul_add, ← mul_add, hx, mul_zero]

private theorem plane_closed (x y : Space) (_hx : x ∈ plane) (_hy : y ∈ plane) :
    algebraB x y ∈ plane := by
  change algebraB x y 0 + algebraB x y 1 + algebraB x y 2 = 0
  rw [algebraB_coord₀, algebraB_coord₁, algebraB_coord₂]
  ring

private noncomputable def planeProduct : plane →ₗ[ℚ] plane →ₗ[ℚ] plane :=
  inheritedProduct algebraB plane plane_closed

private def scalarCoordinate : plane →ₗ[ℚ] ℚ :=
  (coordinateProjection 0 + (2 : ℚ) • coordinateProjection 1).comp plane.subtype

private def nilpotentCoordinate : plane →ₗ[ℚ] ℚ :=
  ((2 : ℚ) • coordinateProjection 0 + (3 : ℚ) • coordinateProjection 1).comp plane.subtype

private theorem scalarCoordinate_apply (p : plane) :
    scalarCoordinate p = p.val 0 + 2 * p.val 1 := rfl

private theorem nilpotentCoordinate_apply (p : plane) :
    nilpotentCoordinate p = 2 * p.val 0 + 3 * p.val 1 := rfl

private theorem plane_third (p : plane) : p.val 2 = -p.val 0 - p.val 1 := by
  have hp : p.val 0 + p.val 1 + p.val 2 = 0 := p.property
  linear_combination hp

private def planeCoordinates : plane ≃ₗ[ℚ] (Fin 2 → ℚ) where
  toLinearMap := LinearMap.pi ![scalarCoordinate, nilpotentCoordinate]
  invFun c := ⟨![-3 * c 0 + 2 * c 1, 2 * c 0 - c 1, c 0 - c 1], by
    change (-3 * c 0 + 2 * c 1) + (2 * c 0 - c 1) + (c 0 - c 1) = 0
    ring⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    fin_cases i
    · change -3 * scalarCoordinate p + 2 * nilpotentCoordinate p = p.val 0
      rw [scalarCoordinate_apply, nilpotentCoordinate_apply]
      ring
    · change 2 * scalarCoordinate p - nilpotentCoordinate p = p.val 1
      rw [scalarCoordinate_apply, nilpotentCoordinate_apply]
      ring
    · change scalarCoordinate p - nilpotentCoordinate p = p.val 2
      rw [scalarCoordinate_apply, nilpotentCoordinate_apply, plane_third p]
      ring
  right_inv c := by
    funext i
    fin_cases i
    · change (-3 * c 0 + 2 * c 1) + 2 * (2 * c 0 - c 1) = c 0
      ring
    · change 2 * (-3 * c 0 + 2 * c 1) + 3 * (2 * c 0 - c 1) = c 1
      ring

private noncomputable def planeBasis : Module.Basis (Fin 2) ℚ plane :=
  Module.Basis.ofEquivFun planeCoordinates

private theorem plane_expansion (p : plane) :
    scalarCoordinate p • planeBasis 0 + nilpotentCoordinate p • planeBasis 1 = p := by
  have h := planeBasis.sum_repr p
  simp only [Fin.sum_univ_two, planeBasis, Module.Basis.ofEquivFun_repr_apply] at h
  exact h

private theorem planeBasis_zero : (planeBasis 0).val = ![-3, 2, 1] := by
  change ((Module.Basis.ofEquivFun planeCoordinates) 0).val = _
  rw [Module.Basis.coe_ofEquivFun]
  funext i
  fin_cases i <;> norm_num [planeCoordinates, Pi.single_apply]

private theorem planeBasis_one : (planeBasis 1).val = ![2, -1, -1] := by
  change ((Module.Basis.ofEquivFun planeCoordinates) 1).val = _
  rw [Module.Basis.coe_ofEquivFun]
  funext i
  fin_cases i <;> norm_num [planeCoordinates, Pi.single_apply]

private theorem planeBasis_products (i j : Fin 2) :
    scalarCoordinate (planeProduct (planeBasis i) (planeBasis j)) =
      (if i = 0 ∧ j = 0 then 1 else 0) ∧
    nilpotentCoordinate (planeProduct (planeBasis i) (planeBasis j)) =
      (if i ≠ j then 1 else 0) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [scalarCoordinate_apply, nilpotentCoordinate_apply, planeProduct, inheritedProduct_val,
      algebraB_coord₀, algebraB_coord₁, planeBasis_zero, planeBasis_one]

private theorem plane_product_coordinates (p q : plane) :
    scalarCoordinate (planeProduct p q) = scalarCoordinate p * scalarCoordinate q ∧
      nilpotentCoordinate (planeProduct p q) =
        nilpotentCoordinate p * scalarCoordinate q +
          scalarCoordinate p * nilpotentCoordinate q := by
  have expand : planeProduct p q =
      planeProduct (scalarCoordinate p • planeBasis 0 + nilpotentCoordinate p • planeBasis 1)
        (scalarCoordinate q • planeBasis 0 + nilpotentCoordinate q • planeBasis 1) :=
    congrArg₂ (fun x y => planeProduct x y) (plane_expansion p).symm (plane_expansion q).symm
  rw [expand]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    planeBasis_products]
  norm_num
  constructor <;> ring

private theorem plane_not_evolution : ¬ IsEvolutionAlgebra planeProduct := by
  classical
  rintro ⟨_, ι, b, hb⟩
  have hscalar : scalarCoordinate ≠ 0 := by
    intro h
    have hu := LinearMap.congr_fun h (planeBasis 0)
    norm_num [scalarCoordinate_apply, planeBasis_zero] at hu
  have hi : ∃ i, scalarCoordinate (b i) ≠ 0 := by
    by_contra h
    apply hscalar
    apply b.ext
    intro i
    simpa using (not_exists.mp h i)
  obtain ⟨i, hi⟩ := hi
  have hcoordinates : scalarCoordinate (b i) • nilpotentCoordinate =
      nilpotentCoordinate (b i) • scalarCoordinate := by
    apply b.ext
    intro j
    by_cases hij : i = j
    · subst j
      simp only [LinearMap.smul_apply, smul_eq_mul]
      exact mul_comm _ _
    · obtain ⟨hL, hK⟩ := plane_product_coordinates (b i) (b j)
      rw [hb i j hij, map_zero] at hL hK
      have hjL : scalarCoordinate (b j) = 0 := (mul_eq_zero.mp hL.symm).resolve_left hi
      rw [hjL, mul_zero, zero_add] at hK
      have hjK : nilpotentCoordinate (b j) = 0 :=
        (mul_eq_zero.mp hK.symm).resolve_left hi
      simp [hjL, hjK]
  have hn := LinearMap.congr_fun hcoordinates (planeBasis 1)
  simp only [LinearMap.smul_apply, smul_eq_mul] at hn
  have hnL : scalarCoordinate (planeBasis 1) = 0 := by
    norm_num [scalarCoordinate_apply, planeBasis_one]
  have hnK : nilpotentCoordinate (planeBasis 1) = 1 := by
    norm_num [nilpotentCoordinate_apply, planeBasis_one]
  rw [hnL, hnK, mul_zero, mul_one] at hn
  exact hi hn

private theorem algebraB_not_hereditary : ¬ Hereditary algebraB := by
  intro h
  exact plane_not_evolution (h plane plane_closed)

/-- A single associated support digraph of a presented natural basis determines heredity. -/
def claim : Prop :=
  ∀ (k : Type) [Field k] [CharZero k]
    (V W ι : Type) [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [Finite ι]
    (μ : V →ₗ[k] V →ₗ[k] V) (ν : W →ₗ[k] W →ₗ[k] W)
    (b : Module.Basis ι k V) (c : Module.Basis ι k W),
    IsEvolutionAlgebra μ → IsEvolutionAlgebra ν →
    (∀ i j, i ≠ j → μ (b i) (b j) = 0) →
    (∀ i j, i ≠ j → ν (c i) (c j) = 0) →
    associatedGraph μ b = associatedGraph ν c → (Hereditary μ ↔ Hereditary ν)

theorem result : ¬ claim := by
  intro h
  have hgraph : associatedGraph algebraA (Pi.basisFun ℚ (Fin 3)) =
      associatedGraph algebraB (Pi.basisFun ℚ (Fin 3)) :=
    algebraA_graph.trans algebraB_graph.symm
  have hereditary_iff := @h ℚ _ _ Space Space (Fin 3) _ _ _ _
    (inferInstance : Finite (Fin 3)) algebraA algebraB
    (Pi.basisFun ℚ (Fin 3)) (Pi.basisFun ℚ (Fin 3))
    algebraA_evolution algebraB_evolution algebraA_natural algebraB_natural hgraph
  exact algebraB_not_hereditary (hereditary_iff.mp algebraA_hereditary)

end D5.S3.QuadraticForms.EvolutionAlgebras.HeredityGraphRefutation
