/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressCommutants
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressCommutants
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.Permutation]
   utility: none
   digest: The conjugate cone meridians fix the Klein-four commutant on the eight addresses, with explicit coordinates for three levels of holonomy. -/

import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.Tactic
import Mathlib.LinearAlgebra.StdBasis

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
open scoped Kronecker

private abbrev SideOperators := Matrix (Fin 2) (Fin 2) ℚ

private def cornerAverage : Matrix Corner Corner ℚ := fun _ _ => 1/4
private def cornerRemainder : Matrix Corner Corner ℚ := 1-cornerAverage

private theorem average_square : cornerAverage*cornerAverage = cornerAverage := by
  ext i j
  simp [Matrix.mul_apply, cornerAverage, Corner, Fintype.card_prod]

private theorem average_remainder : cornerAverage*cornerRemainder = 0 := by
  rw [cornerRemainder, mul_sub, mul_one, average_square, sub_self]

private theorem remainder_average : cornerRemainder*cornerAverage = 0 := by
  rw [cornerRemainder, sub_mul, one_mul, average_square, sub_self]

private theorem remainder_square : cornerRemainder*cornerRemainder = cornerRemainder := by
  change (1-cornerAverage)*cornerRemainder = cornerRemainder
  rw [sub_mul, one_mul, average_remainder, sub_zero]

private def globalLift (blocks : SideOperators × SideOperators) : Operator :=
  blocks.1 ⊗ₖ cornerAverage + blocks.2 ⊗ₖ cornerRemainder

private theorem globalLift_entry (X : SideOperators × SideOperators) (i j : Fin 2) (a b : Corner) :
    globalLift X (i,a) (j,b) =
      if a=b then (X.1 i j + 3 * X.2 i j)/4 else (X.1 i j - X.2 i j)/4 := by
  by_cases h : a=b <;>
    simp [globalLift,cornerAverage,cornerRemainder, Matrix.kronecker_apply,Matrix.one_apply,h] <;> ring

local notation "Full" => fixedAlgebra (id : Equiv.Perm Corner → Equiv.Perm Corner)

private def globalLiftFixed (X : SideOperators × SideOperators) : Full := ⟨globalLift X, by
  apply (fixed_iff _ _).2
  intro h i j a b
  simp only [id_eq, globalLift_entry, EmbeddingLike.apply_eq_iff_eq]⟩

private def globalBlocks (A : Full) : SideOperators × SideOperators :=
  let d := fun i j => A.val (i,(0,0)) (j,(0,0))
  let o := fun i j => A.val (i,(0,0)) (j,(0,1))
  (fun i j => d i j + 3 * o i j, fun i j => d i j - o i j)

private theorem globalBlocks_lift (X : SideOperators × SideOperators) :
    globalBlocks (globalLiftFixed X) = X := by
  apply Prod.ext
  · ext i j
    change globalLift X (i,(0,0)) (j,(0,0)) + 3 * globalLift X (i,(0,0)) (j,(0,1)) = X.1 i j
    norm_num [globalLift_entry] <;> ring
  · ext i j
    change globalLift X (i,(0,0)) (j,(0,0)) - globalLift X (i,(0,0)) (j,(0,1)) = X.2 i j
    norm_num [globalLift_entry] <;> ring

private theorem globalLift_blocks (A : Full) : globalLiftFixed (globalBlocks A) = A := by
  obtain ⟨e, he⟩ := flat_coordinates.2.2
  apply e.injective
  funext ⟨i,j,d⟩
  cases d <;> simp only [he]
  · change globalLift (globalBlocks A) (i,(0,0)) (j,(0,1)) = A.val (i,(0,0)) (j,(0,1))
    norm_num [globalLift_entry,globalBlocks] <;> ring
  · change globalLift (globalBlocks A) (i,(0,0)) (j,(0,0)) = A.val (i,(0,0)) (j,(0,0))
    norm_num [globalLift_entry,globalBlocks] <;> ring

private theorem globalLift_mul (X Y : SideOperators × SideOperators) :
    globalLift (X*Y) = globalLift X * globalLift Y := by
  simp only [globalLift, Prod.fst_mul, Prod.snd_mul, add_mul, mul_add]
  rw [← Matrix.mul_kronecker_mul X.1 Y.1 cornerAverage cornerAverage,
    ← Matrix.mul_kronecker_mul X.1 Y.2 cornerAverage cornerRemainder,
    ← Matrix.mul_kronecker_mul X.2 Y.1 cornerRemainder cornerAverage,
    ← Matrix.mul_kronecker_mul X.2 Y.2 cornerRemainder cornerRemainder]
  simp [average_square, remainder_square, average_remainder, remainder_average]

private theorem globalLift_add (X Y : SideOperators × SideOperators) :
    globalLift (X+Y) = globalLift X + globalLift Y := by
  simp only [globalLift, Prod.fst_add, Prod.snd_add]
  rw [Matrix.add_kronecker X.1 Y.1 cornerAverage, Matrix.add_kronecker X.2 Y.2 cornerRemainder]
  abel

/-- The global fixed address algebra has independent operators on the constant and sum-zero corner spaces. -/
theorem full_commutant_alg_equiv :
    Nonempty (Full ≃ₐ[ℚ] (SideOperators × SideOperators)) :=
  ⟨(show (SideOperators × SideOperators) ≃ₐ[ℚ] Full from
  { toFun := globalLiftFixed
    invFun := globalBlocks
    left_inv := globalBlocks_lift
    right_inv := globalLift_blocks
    map_mul' := fun X Y => Subtype.ext (globalLift_mul X Y)
    map_add' := fun X Y => Subtype.ext (globalLift_add X Y)
    commutes' := by
      intro q
      apply Subtype.ext
      ext ⟨i,a⟩ ⟨j,b⟩
      change globalLift (algebraMap ℚ (SideOperators × SideOperators) q) (i,a) (j,b) =
        algebraMap ℚ Operator q (i,a) (j,b)
      by_cases hij : i=j <;> by_cases hab : a=b <;>
        simp [globalLift_entry, Algebra.algebraMap_eq_smul_one, Matrix.one_apply, hij,hab] <;> ring }).symm⟩

private abbrev MeridianIndex := Fin 2 × Fin 2
private abbrev MeridianMatrix := Matrix MeridianIndex MeridianIndex ℚ
private abbrev MeridianFixed := fixedAlgebra coneMove

private def meridianBlock (D O : MeridianMatrix) : Operator :=
  fun a b => if a.2.1 = b.2.1 then D (a.1,a.2.2) (b.1,b.2.2) else O (a.1,a.2.2) (b.1,b.2.2)

private theorem meridianBlock_fixed (D O : MeridianMatrix) :
    meridianBlock D O ∈ MeridianFixed := by
  apply (fixed_iff coneMove _).2
  rintro h i j ⟨x,u⟩ ⟨y,v⟩
  simp [meridianBlock, coneMove]

private def meridianDiagonal (A : Operator) : MeridianMatrix :=
  fun a b => A (a.1,0,a.2) (b.1,0,b.2)

private def meridianOff (A : Operator) : MeridianMatrix :=
  fun a b => A (a.1,0,a.2) (b.1,1,b.2)

private theorem meridian_entries (A : MeridianFixed) :
    meridianBlock (meridianDiagonal A.val) (meridianOff A.val) = A.val := by
  ext ⟨i,x,u⟩ ⟨j,y,v⟩
  have invariant := (fixed_iff coneMove A.val).1 A.property
  fin_cases x <;> fin_cases y
  · rfl
  · rfl
  · have h := invariant 1 i j (0,u) (1,v)
    simpa [meridianBlock, meridianOff, coneMove] using h.symm
  · have h := invariant 1 i j (0,u) (0,v)
    simpa [meridianBlock, meridianDiagonal, coneMove] using h.symm

private theorem meridianBlock_mul (P Q R S : MeridianMatrix) :
    meridianBlock P Q * meridianBlock R S =
      meridianBlock (P*R+Q*S) (P*S+Q*R) := by
  ext ⟨i,x,u⟩ ⟨j,y,v⟩
  fin_cases x <;> fin_cases y <;>
    norm_num [meridianBlock,Matrix.mul_apply,Matrix.add_apply,Fintype.sum_prod_type,
      Fin.sum_univ_two] <;> ring

private def meridianLift (blocks : MeridianMatrix × MeridianMatrix) : Operator :=
  meridianBlock ((1/2:ℚ) • (blocks.1+blocks.2)) ((1/2:ℚ) • (blocks.1-blocks.2))

/-- A single meridian has two rational sign spaces with four coordinates
each. Its commuting algebra is the product of their two matrix algebras. -/
theorem cone_commutant_alg_equiv :
    Nonempty (MeridianFixed ≃ₐ[ℚ] (MeridianMatrix × MeridianMatrix)) :=
  ⟨(show (MeridianMatrix × MeridianMatrix) ≃ₐ[ℚ] MeridianFixed from
    { toFun := fun X => ⟨meridianLift X, meridianBlock_fixed _ _⟩
      invFun := fun A => (meridianDiagonal A.val + meridianOff A.val,
        meridianDiagonal A.val - meridianOff A.val)
      left_inv := by
        intro X
        apply Prod.ext <;> ext i j <;>
          norm_num [meridianDiagonal,meridianOff,meridianLift,meridianBlock,Matrix.add_apply,
            Matrix.sub_apply,Matrix.smul_apply] <;> ring
      right_inv := by
        intro A
        apply Subtype.ext
        change meridianLift _ = A.val
        rw [← meridian_entries A]
        ext ⟨i,x,u⟩ ⟨j,y,v⟩
        by_cases h : x = y <;>
          norm_num [meridianDiagonal,meridianOff,meridianLift,meridianBlock,Matrix.add_apply,
            Matrix.sub_apply,Matrix.smul_apply,h] <;> ring
      map_mul' := by
        intro X Y
        apply Subtype.ext
        change meridianLift (X*Y) = meridianLift X * meridianLift Y
        unfold meridianLift
        rw [meridianBlock_mul]
        ext ⟨i,x,u⟩ ⟨j,y,v⟩
        by_cases h : x=y <;>
          norm_num [meridianBlock,Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,
            Matrix.smul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,h] <;> ring
      map_add' := by
        intro X Y
        apply Subtype.ext
        change meridianLift (X+Y) = meridianLift X + meridianLift Y
        ext ⟨i,x,u⟩ ⟨j,y,v⟩
        by_cases h : x=y <;>
          norm_num [meridianLift,meridianBlock,Matrix.add_apply,Matrix.sub_apply,
            Matrix.smul_apply,h] <;> ring
      commutes' := by
        intro q
        apply Subtype.ext
        ext ⟨i,x,u⟩ ⟨j,y,v⟩
        fin_cases i <;> fin_cases x <;> fin_cases u <;> fin_cases j <;>
          fin_cases y <;> fin_cases v <;>
          norm_num [meridianLift,meridianBlock,Algebra.algebraMap_eq_smul_one,
            Matrix.one_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply] <;> ring }).symm⟩

/-- Adjacency of two distinct corners in the four-corner address model. -/
def cornerSwitch : Matrix Corner Corner ℚ :=
  fun x y => if x = y then 0 else 1

/-- The eight global orbit sums are the side matrix units tensored with
the identity or the complete-graph adjacency on the four corners.
Two corner changes have three returns and two paths to any other corner. -/
theorem global_orbit_sum_basis :
    (∃ b : Module.Basis (Fin 2 × Fin 2 × Bool) ℚ Full,
      ∀ s t d, (b (s,t,d)).val =
        Matrix.single s t (1 : ℚ) ⊗ₖ (if d then 1 else cornerSwitch)) ∧
      cornerSwitch * cornerSwitch = (3 : ℚ) • (1 : Matrix Corner Corner ℚ) + (2 : ℚ) • cornerSwitch := by
  refine ⟨⟨(Pi.basisFun ℚ (Fin 2 × Fin 2 × Bool)).map fullChart.coordinates.symm, ?_⟩, ?_⟩
  · intro s t d
    ext ⟨i,x⟩ ⟨j,y⟩
    rw [Module.Basis.map_apply, Pi.basisFun_apply]
    change (Pi.single (s,t,d) (1 : ℚ) : (Fin 2 × Fin 2 × Bool) → ℚ)
      (i,j,decide (x = y)) =
      (Matrix.single s t (1 : ℚ) ⊗ₖ (if d then 1 else cornerSwitch)) (i,x) (j,y)
    rw [Matrix.kronecker_apply]
    by_cases hi : i = s <;> by_cases hj : j = t <;> by_cases hxy : x = y <;> cases d <;>
      simp [Pi.single_apply, Matrix.single_apply, Matrix.one_apply, cornerSwitch, hi, hj, hxy, eq_comm]
  · ext ⟨a,b⟩ ⟨c,d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [cornerSwitch, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.one_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two]

end D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants
