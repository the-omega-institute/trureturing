/- GID: D5/S3/Geometry/AngularReadouts/SplitPathProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SplitPathProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The raw pinned walls of the explicit cubic graph yield the matrix permanent by a true-state wall-weight projection. -/
import D5.S3.Geometry.AngularReadouts.SplitPathSurvivors
import D5.S3.Geometry.AngularReadouts.SplitPathWallLabels
import Mathlib.Algebra.MvPolynomial.Basic

namespace D5.S3.Geometry.AngularReadouts.SplitPathProjection
open BrightCapMatching SplitPathGraph SplitPathWallLabels SplitPathSurvivors
set_option autoImplicit false
open scoped Classical

variable {m : ℕ}

abbrev Witness (m : ℕ) := {a : Label (graph m) // valid (layout m) a ∧ Pinned a}

private theorem of_read {a : Label (graph m)} (h : Survives (readBits a)) :
    valid (layout m) a ∧ Pinned a :=
  ⟨(valid_iff_once a).2 h.once,(pinned_iff a).2 ⟨h.gap,h.first,h.last⟩⟩

noncomputable def incidenceEquiv (m : ℕ) : Witness m ≃ {x : Bits m // Survives x} where
  toFun a := ⟨readBits a.val,by
    obtain ⟨g,f,l⟩ := (pinned_iff a.val).1 a.property.2
    exact ⟨read_coherent _,(valid_iff_once _).1 a.property.1,g,f,l⟩⟩
  invFun x := by
    let y := (⟨x.val,x.property.agree⟩ : {x : Bits m // Coherent x})
    let a := (edgeEquiv m).symm y
    have eq : readBits a = x.val := congrArg Subtype.val ((edgeEquiv m).apply_symm_apply y)
    exact ⟨a,of_read (eq ▸ x.property)⟩
  left_inv a := Subtype.ext ((edgeEquiv m).symm_apply_apply a.val)
  right_inv x := by
    apply Subtype.ext
    let y : {z : Bits m // Coherent z} := ⟨x.val,x.property.agree⟩
    exact congrArg (fun z : {t : Bits m // Coherent t} => z.val) ((edgeEquiv m).apply_symm_apply y)

noncomputable def gridEquiv (m : ℕ) : Witness m ≃ SplitPathMatching.Witness (m+2) :=
  (incidenceEquiv m).trans (survivorEquiv m)

noncomputable instance (m : ℕ) : Fintype (Witness m) := Fintype.ofEquiv _ (gridEquiv m).symm

noncomputable def matrixWall (i j : Fin (m+2)) := wall (false,i,Sum.inl j) 2

theorem grid_mark (a : Witness m) (i j : Fin (m+2)) :
    (gridEquiv m a).val.mark i j = a.val (matrixWall i j) := by
  change readBits a.val (false,i,Sum.inl j) 2 = _
  simp [matrixWall,read_at]

theorem matrix_wall_injective :
    Function.Injective (fun p : Fin (m+2) × Fin (m+2) => matrixWall p.1 p.2) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  have eq := congrArg Subtype.val h
  change s((false,i,Sum.inl j), (true,j,Sum.inl i)) =
    s((false,k,Sum.inl l), (true,l,Sum.inl k)) at eq
  simp at eq
  exact Prod.ext eq.1.1 eq.1.2

noncomputable def permutationEquiv (m : ℕ) : Witness m ≃ Equiv.Perm (Fin (m+2)) :=
  (gridEquiv m).trans (SplitPathMatching.permutationEquiv (m+2))

theorem matrix_bit (a : Witness m) (i j : Fin (m+2)) :
    a.val (matrixWall i j) = true ↔ i = permutationEquiv m a j := by
  rw [← grid_mark]
  exact PermutationTiles.mark_iff (SplitPathMatching.tilingEquiv _ (gridEquiv m a)) i j

/-- Extra false pins on forbidden matrix edges give exactly the Boolean
    perfect-matching instance for the corresponding bipartite graph. -/
theorem decision_iff (B : Matrix (Fin (m+2)) (Fin (m+2)) Bool) :
    (∃ a : Witness m, ∀ i j, a.val (matrixWall i j) = true → B i j = true) ↔
    ∃ p : Equiv.Perm (Fin (m+2)), ∀ j, B (p j) j = true := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨permutationEquiv m a,fun j => h _ j ((matrix_bit a _ _).2 rfl)⟩
  · rintro ⟨p,h⟩
    refine ⟨(permutationEquiv m).symm p,?_⟩
    intro i j on
    have eq := (matrix_bit _ i j).1 on
    rw [Equiv.apply_symm_apply] at eq
    exact eq ▸ h j

variable {R : Type*} [CommSemiring R]

theorem matrix_sum (A : Matrix (Fin (m+2)) (Fin (m+2)) R) :
    (∑ a : Witness m, ∏ j, ∏ i, if a.val (matrixWall i j) then A i j else 1) =
      A.permanent := by
  rw [← SplitPathMatching.sum_eq_permanent]
  have h := (gridEquiv m).sum_comp (fun g => ∏ j, ∏ i, if g.val.mark i j then A i j else 1)
  simpa only [grid_mark] using h

/-- Project the true-state variable of a matrix wall to its entry and every other
    true-state variable to one. All false-state weights are one. -/
noncomputable def specialize (A : Matrix (Fin (m+2)) (Fin (m+2)) R) (e : (graph m).edgeSet) : R :=
  if h : ∃ p : Fin (m+2) × Fin (m+2), matrixWall p.1 p.2 = e then
    A h.choose.1 h.choose.2
  else 1

theorem specialize_matrix (A : Matrix (Fin (m+2)) (Fin (m+2)) R) (i j : Fin (m+2)) :
    specialize A (matrixWall i j) = A i j := by
  unfold specialize
  split
  next h =>
    have eq : h.choose = (i,j) := matrix_wall_injective h.choose_spec
    rw [eq]
  next h => exact (h ⟨(i,j),rfl⟩).elim

/-- All raw walls participate in the witness monomial. -/
noncomputable def enumerator (T : (graph m).edgeSet → R) : R :=
  ∑ a : Witness m, ∏ e, if a.val e then T e else 1

theorem project_permanent (A : Matrix (Fin (m+2)) (Fin (m+2)) R) :
    enumerator (specialize A) = A.permanent := by
  rw [← matrix_sum]
  unfold enumerator
  apply Finset.sum_congr rfl
  intro a _
  let f := fun p : Fin (m+2) × Fin (m+2) => matrixWall p.1 p.2
  let w := fun e => if a.val e then specialize A e else 1
  change (∏ e, w e) = _
  calc
    (∏ e, w e) = ∏ e ∈ Finset.univ.image f, w e := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro e _ out
      have absent : ¬ ∃ p : Fin (m+2) × Fin (m+2), matrixWall p.1 p.2 = e := by
        rintro ⟨p,rfl⟩
        exact out (Finset.mem_image_of_mem f (Finset.mem_univ p))
      have unit : specialize A e = 1 := dite_eq_right absent
      simp [w,unit]
    _ = ∏ p, w (f p) := Finset.prod_image matrix_wall_injective.injOn
    _ = ∏ j, ∏ i, if a.val (matrixWall i j) then A i j else 1 := by
      rw [Fintype.prod_prod_type_right]
      simp [w,f,specialize_matrix]

/-- The generic rational polynomial, with one independent matrix indeterminate
    per matrix wall. -/
theorem generic_permanent (m : ℕ) :
    let A : Matrix (Fin (m+2)) (Fin (m+2)) (MvPolynomial (Fin (m+2) × Fin (m+2)) ℚ) :=
      Matrix.of fun i j => MvPolynomial.X (i,j)
    enumerator (specialize A) = A.permanent := project_permanent _

end D5.S3.Geometry.AngularReadouts.SplitPathProjection
