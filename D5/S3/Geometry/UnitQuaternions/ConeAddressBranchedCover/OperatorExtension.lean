/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/OperatorExtension
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/OperatorExtension
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The transported rational address algebra detects each nonidentity cone meridian. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.DevelopingTransport
import D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.OperatorExtension

open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants

private theorem matrix_moves_basis_projection (p : Equiv.Perm Corner) (w : Corner)
    (moves : p w ≠ w) :
    let a : Address := (0,w)
    (Matrix.single a a 1 : Operator) ∉ fixedAlgebra (fun _ : Unit => p) := by
  classical
  dsimp
  intro fixed
  rw [fixedAlgebra, Subalgebra.mem_centralizer_iff] at fixed
  have comm := fixed ((transport p).permMatrix ℚ) ⟨(), rfl⟩
  change (transport p).toPEquiv.toMatrix * Matrix.single (0,w) (0,w) (1:ℚ) =
    Matrix.single (0,w) (0,w) (1:ℚ) * (transport p).toPEquiv.toMatrix at comm
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv] at comm
  have entry := congrFun (congrFun comm (0,w)) (0,p w)
  have diff : (0,p w) ≠ (0,w) := fun eq => moves (congrArg Prod.snd eq)
  simp [Matrix.submatrix, transport, diff, diff.symm, moves, moves.symm] at entry

/-- The simultaneous action on the two antipodal copies detects every nonidentity
tetrahedral permutation on the rational address algebra. -/
theorem fixes_every_operator_iff (p : Equiv.Perm Corner) :
    (∀ A : Operator, A ∈ fixedAlgebra (fun _ : Unit => p)) ↔ p = 1 := by
  constructor
  · intro all
    apply Equiv.ext
    intro w
    change p w = w
    by_contra notFixed
    exact matrix_moves_basis_projection p w notFixed (all _)
  · rintro rfl A
    rw [fixedAlgebra, Subalgebra.mem_centralizer_iff]
    rintro _ ⟨⟨⟩, rfl⟩
    have identity : transport (1 : Equiv.Perm Corner) = 1 := by
      apply Equiv.ext
      rintro ⟨side,w⟩
      rfl
    simp [identity]


private def addressLabels : D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing.Vertex ≃ Corner :=
  (finProdFinEquiv (m := 2) (n := 2)).symm

def addressMeridian (v : D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing.Vertex) : Equiv.Perm Corner :=
  addressLabels.symm.trans ((D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.DevelopingTransport.meridianPermutation v).trans addressLabels)

/-- A one-sheet lift has the original meridian. Its action changes an operator
already on a single address-copy, so the full system cannot extend across that cone. -/
theorem one_sheet_meridian_obstructs (v : D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing.Vertex) :
    ∃ A : Operator, A ∉ fixedAlgebra (fun _ : Unit => addressMeridian v) := by
  let w : Corner := addressLabels 0
  have moves : addressMeridian v w ≠ w := by
    intro eq
    apply D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.DevelopingTransport.meridian_has_no_fixed_corner v 0
    apply addressLabels.injective
    simpa [addressMeridian, w] using eq
  exact ⟨Matrix.single (0,w) (0,w) 1, matrix_moves_basis_projection _ _ moves⟩

/-- The square of each meridian acts trivially on the full address algebra. -/
theorem double_sheet_meridian_fixes (v : D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing.Vertex) (A : Operator) :
    A ∈ fixedAlgebra (fun _ : Unit => addressMeridian v * addressMeridian v) := by
  apply (fixes_every_operator_iff _).2 _ A
  apply Equiv.ext
  intro w
  change addressMeridian v (addressMeridian v w) = w
  have square (w' : D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing.Vertex) :
      D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.DevelopingTransport.meridianPermutation v (D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.DevelopingTransport.meridianPermutation v w') = w' :=
    (D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.DevelopingTransport.meridianPermutation v).left_inv w'
  unfold addressMeridian
  simp [square]


private def meridianTranslation : D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing.Vertex → Corner :=
  ![(0,1),(1,0),(1,0),(1,1)]

private theorem meridian_equals_translation :
    ∀ v w, addressMeridian v w = normalMove (meridianTranslation v) w := by
  decide +kernel

private theorem each_nonzero_translation :
    ∀ t : Corner, t ≠ 0 → ∃ v, meridianTranslation v = t := by
  decide +kernel

/-- The actual meridians of the four vertex links generate the exact operator
constraints of the frozen Klein-four commutant. -/
theorem original_meridians_commutant : fixedAlgebra addressMeridian = fixedAlgebra normalMove := by
  apply SetLike.ext
  intro A
  simp only [fixedAlgebra, Subalgebra.mem_centralizer_iff]
  constructor
  · rintro h _ ⟨t,rfl⟩
    by_cases zero : t = 0
    · subst t
      have trivial : normalMove (0 : Corner) = 1 := by
        apply Equiv.ext
        intro w
        change 0+w = w
        exact zero_add _
      have identity : transport (1 : Equiv.Perm Corner) = 1 := by
        apply Equiv.ext
        rintro ⟨side,w⟩
        rfl
      simp [trivial, identity]
    · obtain ⟨v,hv⟩ := each_nonzero_translation t zero
      have eq : addressMeridian v = normalMove t := by
        apply Equiv.ext
        intro w
        simpa [hv] using meridian_equals_translation v w
      exact h _ ⟨v, congrArg (fun p => (transport p).permMatrix ℚ) eq⟩
  · rintro h _ ⟨v,rfl⟩
    have eq : addressMeridian v = normalMove (meridianTranslation v) :=
      Equiv.ext (meridian_equals_translation v)
    exact h _ ⟨meridianTranslation v, congrArg (fun p => (transport p).permMatrix ℚ) eq.symm⟩

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.OperatorExtension
