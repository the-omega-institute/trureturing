/- GID: D5/S3/Geometry/AngularReadouts/IntervalRookPermanent
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/IntervalRookPermanent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A cubic family of contiguous window lists with physical true-frame weights projects to the generic rational permanent. -/
import D5.S3.Geometry.AngularReadouts.IntervalLiteralProjection
import D5.S3.Geometry.AngularReadouts.IntervalTerminalWeight
import D5.S3.Geometry.AngularReadouts.ThreeLiteralReverseProjection

namespace D5.S3.Geometry.AngularReadouts.IntervalRookPermanent
open IntervalDifferenceCompiler IntervalLiteralProjection IntervalTerminalWeight
open ThreeLiteralReverseProjection ThreeLiteralRookClauses MvPolynomial
set_option autoImplicit false

def jumps (n : ℕ) := 3*(Area n+n)+(Clauses n+Area n)

def terminal (n : ℕ) : ℚ := ((2:ℚ)^jumps n)⁻¹ - 1

theorem sizes (n : ℕ) :
    let es := bans (markedBoard n)
    length es+1 = 7*jumps n+1 ∧
    (compile es).length = 10*(Area n+n)+4*(Clauses n+Area n) := by
  dsimp only
  rw [window_count,length,ban_count]
  unfold jumps
  omega

/-- Rook weights are matrix entries, row-marker weights are -1, complementary
    slots have unit weight and the free final frame carries a rational constant. -/
theorem projection {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R] (A : Matrix (Fin n) (Fin n) R) :
    padded (bans (markedBoard n)) (weights (substitution A)) (algebraMap ℚ R (terminal n)) =
    A.permanent := by
  have dup (c : Fin (Clauses n+Area n)) : markedBoard n (c,1) = markedBoard n (c,2) := by
    simp only [markedBoard]
    cases finSumFinEquiv.symm c <;> rfl
  have exponent : Area n+n+(Area n+n)+(Area n+n+(Clauses n+Area n))=jumps n := by unfold jumps; omega
  have scale : (2:ℚ)^jumps n * (1+terminal n) = 1 := by
    unfold terminal
    rw [show 1+(((2:ℚ)^jumps n)⁻¹-1) = ((2:ℚ)^jumps n)⁻¹ by ring, mul_inv_cancel₀ (by positivity)]
  have mapped := congrArg (algebraMap ℚ R) scale
  simp only [map_mul,map_pow,map_ofNat,map_one,map_add] at mapped
  rw [padded_eq,literal_sum _ dup,marked_permanent,exponent]
  calc
    _ = ((2:R)^jumps n * (1+algebraMap ℚ R (terminal n))) * A.permanent := by ring
    _ = _ := by rw [mapped,one_mul]

theorem generic (n : ℕ) :
    let A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℚ) := Matrix.of fun i j => X (i,j)
    padded (bans (markedBoard n)) (weights (substitution A))
      (algebraMap ℚ _ (terminal n)) = A.permanent :=
  projection _

abbrev Coordinate (n : ℕ) := Option (Fin ((Area n+n)+(Area n+n)))

/-- Each variable is a true-frame weight at a fixed raw tape position. -/
noncomputable def family (n : ℕ) : MvPolynomial (Coordinate n) ℚ :=
  padded (bans (markedBoard n)) (fun i => X (some i)) (X none)

noncomputable def projectVariable {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (A : Matrix (Fin n) (Fin n) R) : Coordinate n → R
  | none => algebraMap ℚ R (terminal n)
  | some i => weights (substitution A) i

theorem project_image {k : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (A : Matrix (Fin k) (Fin k) R) (i : Coordinate k) :
    (∃ q : ℚ, projectVariable A i=algebraMap ℚ R q) ∨ ∃ x y, projectVariable A i=A x y := by
  cases i with
  | none => exact Or.inl ⟨_,rfl⟩
  | some i =>
    simp only [projectVariable,weights]
    cases finSumFinEquiv.symm i with
    | inr _ => exact Or.inl ⟨1,by simp⟩
    | inl x =>
      simp only [Sum.elim_inl,substitution]
      cases finSumFinEquiv.symm x with
      | inr _ => exact Or.inl ⟨-1,by simp⟩
      | inl e => exact Or.inr ⟨_,_,rfl⟩

/-- Ordinary substitution in the source polynomial itself. -/
theorem aeval_family {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R] (A : Matrix (Fin n) (Fin n) R) :
    aeval (projectVariable A) (family n) = A.permanent := by
  rw [← projection A]
  simp only [family,padded,map_sum,map_mul,IntervalWeightedSum.monomial,map_prod,apply_ite,
    aeval_X,map_one,projectVariable]

end D5.S3.Geometry.AngularReadouts.IntervalRookPermanent
