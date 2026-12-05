/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressCommutants
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressCommutants
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.Permutation]
   utility: none
   digest: The conjugate cone meridians fix the Klein-four commutant on the eight addresses, with explicit coordinates for three levels of holonomy. -/

import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.Tactic

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants

noncomputable section
set_option autoImplicit false

/-- The four tetrahedral vertex labels under Klein-four translation. -/
abbrev Corner := Fin 2 × Fin 2
/-- The two antipodally matched copies of those labels. -/
abbrev Address := Fin 2 × Corner
/-- Rational operators in the marked eight-address basis. -/
abbrev Operator := Matrix Address Address ℚ

/-- Relabel the tetrahedral corners on both antipodally matched copies. -/
def transport (p : Equiv.Perm Corner) : Equiv.Perm Address :=
  (Equiv.refl (Fin 2)).prodCongr p

/-- Operators commuting with all the given permutation matrices. -/
def fixedAlgebra {H : Type} (moves : H → Equiv.Perm Corner) : Subalgebra ℚ Operator :=
  Subalgebra.centralizer ℚ (Set.range fun h => (transport (moves h)).permMatrix ℚ)

private theorem fixed_iff {H : Type} (moves : H → Equiv.Perm Corner) (A : Operator) :
    A ∈ fixedAlgebra moves ↔
      ∀ h (i j : Fin 2) (x y : Corner), A (i, moves h x) (j, moves h y) = A (i,x) (j,y) := by
  rw [fixedAlgebra, Subalgebra.mem_centralizer_iff]
  constructor
  · intro h g i j x y
    obtain eq := h _ ⟨g, rfl⟩
    change (transport (moves g)).toPEquiv.toMatrix * A = A * (transport (moves g)).toPEquiv.toMatrix at eq
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv] at eq
    have atEntry := congrFun (congrFun eq (i,x)) (transport (moves g) (j,y))
    simpa [Matrix.submatrix, transport] using atEntry
  · rintro h _ ⟨g, rfl⟩
    change (transport (moves g)).toPEquiv.toMatrix * A = A * (transport (moves g)).toPEquiv.toMatrix
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    ext ⟨i,x⟩ ⟨j,y⟩
    simpa [Matrix.submatrix, transport] using h g i j x ((moves g).symm y)

private structure OrbitChart {H : Type} (moves : H → Equiv.Perm Corner) (D : Type) where
  label : Corner → Corner → D
  rep : D → Corner × Corner
  invariant : ∀ h x y, label (moves h x) (moves h y) = label x y
  sectionLabel : ∀ d, label (rep d).1 (rep d).2 = d
  reaches : ∀ x y, ∃ h, moves h (rep (label x y)).1 = x ∧ moves h (rep (label x y)).2 = y

private def OrbitChart.coordinates {H D : Type} {moves : H → Equiv.Perm Corner}
    (c : OrbitChart moves D) : fixedAlgebra moves ≃ₗ[ℚ] ((Fin 2 × Fin 2 × D) → ℚ) where
  toFun A q := A.val (q.1,(c.rep q.2.2).1) (q.2.1,(c.rep q.2.2).2)
  invFun b := ⟨fun a a' => b (a.1,a'.1,c.label a.2 a'.2), (fixed_iff _ _).2 (by
    intro h i j x y
    change b (i,j,c.label (moves h x) (moves h y)) = b (i,j,c.label x y)
    rw [c.invariant])⟩
  left_inv A := by
    apply Subtype.ext
    ext ⟨i,x⟩ ⟨j,y⟩
    obtain ⟨h,hx,hy⟩ := c.reaches x y
    exact ((hx ▸ hy ▸ (fixed_iff _ _).1 A.property h i j (c.rep (c.label x y)).1
      (c.rep (c.label x y)).2)).symm
  right_inv b := by
    funext ⟨i,j,d⟩
    change b (i,j,c.label (c.rep d).1 (c.rep d).2) = b (i,j,d)
    rw [c.sectionLabel]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The two powers of one double transposition on the four corners. -/
def coneMove (t : Fin 2) : Equiv.Perm Corner := (Equiv.addLeft t).prodCongr (Equiv.refl _)

/-- All four translations of the Klein group on its regular set. -/
def normalMove (t : Corner) : Equiv.Perm Corner := Equiv.addLeft t

private def coneChart : OrbitChart coneMove (Fin 2 × Fin 2 × Fin 2) where
  label x y := (x.2, y.2, y.1-x.1)
  rep d := ((0,d.1),(d.2.2,d.2.1))
  invariant := by decide
  sectionLabel := by decide
  reaches := by decide

private def normalChart : OrbitChart normalMove Corner where
  label x y := y-x
  rep d := (0,d)
  invariant := by decide
  sectionLabel := by decide
  reaches := by decide

private def fullChart : OrbitChart (id : Equiv.Perm Corner → _) Bool where
  label x y := decide (x = y)
  rep d := ((0,0),if d then (0,0) else (0,1))
  invariant := by intro p x y; simp
  sectionLabel := by decide
  reaches := by decide

/-- A cone meridian transported to an arbitrary tetrahedral marking. -/
def markedCone (p : Equiv.Perm Corner) (t : Fin 2) : Equiv.Perm Corner :=
  p * coneMove t * p⁻¹

private theorem conjugate_translation (p : Equiv.Perm Corner) (t : Fin 2) :
    ∃ d, markedCone p t = normalMove d := by
  revert p t
  decide +kernel

private theorem translation_conjugate (d : Corner) :
    ∃ p t, normalMove d = markedCone p t := by
  revert d
  decide +kernel

/-- Invariance under every conjugate cone meridian is equivalent to
invariance under every translation of the four tetrahedral labels. -/
theorem all_cones_iff (A : Operator) :
    (∀ p : Equiv.Perm Corner, A ∈ fixedAlgebra (markedCone p)) ↔
    A ∈ fixedAlgebra normalMove := by
  simp only [fixed_iff]
  constructor
  · intro h d
    obtain ⟨p,t,e⟩ := translation_conjugate d
    rw [e]
    exact h p t
  · intro h p t
    obtain ⟨d,e⟩ := conjugate_translation p t
    rw [e]
    exact h d

/-- The actual matrix commutants have 32, 16 and 8 independent rational coordinates. -/
theorem flat_coordinates :
    (∃ e : fixedAlgebra coneMove ≃ₗ[ℚ] ((Fin 2 × Fin 2 × (Fin 2 × Fin 2 × Fin 2)) → ℚ),
      ∀ A i j s t d, e A (i,j,s,t,d) = A.val (i,(0,s)) (j,(d,t))) ∧
    (∃ e : fixedAlgebra normalMove ≃ₗ[ℚ] ((Fin 2 × Fin 2 × Corner) → ℚ),
      ∀ A i j d, e A (i,j,d) = A.val (i,0) (j,d)) ∧
    (∃ e : fixedAlgebra (id : Equiv.Perm Corner → _) ≃ₗ[ℚ] ((Fin 2 × Fin 2 × Bool) → ℚ),
      ∀ A i j d, e A (i,j,d) = A.val (i,(0,0)) (j,if d then (0,0) else (0,1))) := by
  exact ⟨⟨coneChart.coordinates, by intros; rfl⟩, ⟨normalChart.coordinates, by intros; rfl⟩,
    ⟨fullChart.coordinates, by intros; rfl⟩⟩

end
end D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants
