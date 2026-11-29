/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphAutomorphismFunctor
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphAutomorphismFunctor
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Base change and the product coordinate algebra for paired digraph automorphisms. -/

import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.CategoryTheory.NatIso
import Mathlib.CategoryTheory.Yoneda
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.TensorProduct.Pi
import D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphRingPoints
import OmegaBuild.Commands

/-!
# Base change and representation of the paired digraph automorphism functor

Ring homomorphisms act entrywise on actual automorphism matrices.
The natural group-valued classification identifies the automorphisms with
the convolution points of the product of a roots-of-unity scheme and a
finite constant group scheme.
-/

compile_only_with_mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphAutomorphismFunctor

open scoped BigOperators Matrix
open Function PairedDigraphRingPoints
open PairedDigraphEvolutionAlgebra (GraphAut)

section

variable {K : Type*} [CommRing K] {S : Type*} [CommRing S] {T : Type*} [CommRing T]
variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
variable (R : V → V → Prop) [DecidableRel R]

/-- A ring homomorphism sends the root and every idempotent to its image. -/
private def mapParameters (g : K →+* S) (t : Parameters R K m) : Parameters R S m :=
  (⟨Units.map g.toMonoidHom t.1.val, (mem_rootsOfUnity' _ _).2
      (by change (g (t.1.val : K)) ^ (m - 1) = 1
          rw [← map_pow, (mem_rootsOfUnity' _ _).1 t.1.property, map_one])⟩,
    ⟨g ∘ t.2.val, t.2.property.map g⟩)

private theorem map_actionMatrix (g : K →+* S) (t : Parameters R K m) :
    (actionMatrix R t).map g = actionMatrix R (mapParameters R g t) := by
  ext i j
  change g ((t.1.val : K) * ∑ σ, if j = rowPerm R σ i then t.2.val σ else 0) =
    g (t.1.val : K) * ∑ σ, if j = rowPerm R σ i then g (t.2.val σ) else 0
  simp only [map_mul, map_sum, apply_ite g, map_zero]

private theorem mapParameters_id (t : Parameters R K m) :
    mapParameters R (RingHom.id K) t = t := by
  apply Prod.ext
  · apply Subtype.ext
    apply Units.ext
    rfl
  · apply Subtype.ext
    rfl

private theorem mapParameters_comp (g : K →+* S) (j : S →+* T) (t : Parameters R K m) :
    mapParameters R (j.comp g) t = mapParameters R j (mapParameters R g t) := by
  apply Prod.ext
  · apply Subtype.ext
    apply Units.ext
    rfl
  · apply Subtype.ext
    rfl

variable [Nonempty V] (hm : 2 ≤ m) (hR : ∀ v, ¬ R v v)
  (hc : ∀ v w, Relation.ReflTransGen R v w)

/-- Base change on actual linear automorphisms, characterized by applying
the ring map to each matrix coefficient. -/
private def baseChangeFun (g : K →+* S) (f : Automorphisms R K m) : Automorphisms R S m :=
  actionAut R hm hR (mapParameters R g ((automorphismEquiv R hm hR hc).symm f))

private theorem baseChangeFun_matrix (g : K →+* S) (f : Automorphisms R K m) :
    automorphismMatrix R (baseChangeFun R hm hR hc g f) = (automorphismMatrix R f).map g := by
  unfold baseChangeFun
  rw [actionAut_matrix, ← map_actionMatrix, ← actionAut_matrix R hm hR]
  change (automorphismMatrix R ((automorphismEquiv R hm hR hc)
    ((automorphismEquiv R hm hR hc).symm f))).map g = _
  rw [Equiv.apply_symm_apply]

def baseChange (g : K →+* S) : Automorphisms R K m →* Automorphisms R S m where
  toFun := baseChangeFun R hm hR hc g
  map_one' := by
    apply automorphismMatrix_injective R
    rw [baseChangeFun_matrix, automorphismMatrix_one, automorphismMatrix_one]
    exact map_one (g.mapMatrix)
  map_mul' f j := by
    apply automorphismMatrix_injective R
    rw [baseChangeFun_matrix, automorphismMatrix_mul, automorphismMatrix_mul,
      baseChangeFun_matrix, baseChangeFun_matrix]
    exact map_mul (g.mapMatrix) _ _

theorem baseChange_matrix (g : K →+* S) (f : Automorphisms R K m) :
    automorphismMatrix R (baseChange R hm hR hc g f) = (automorphismMatrix R f).map g :=
  baseChangeFun_matrix R hm hR hc g f

private theorem baseChange_id :
    baseChange R hm hR hc (RingHom.id K) = MonoidHom.id (Automorphisms R K m) := by
  apply MonoidHom.ext
  intro f
  apply automorphismMatrix_injective R
  rw [baseChange_matrix]
  rfl

private theorem baseChange_comp (g : K →+* S) (j : S →+* T) :
    baseChange R hm hR hc (j.comp g) =
      (baseChange R hm hR hc j).comp (baseChange R hm hR hc g) := by
  apply MonoidHom.ext
  intro f
  apply automorphismMatrix_injective R
  rw [MonoidHom.comp_apply, baseChange_matrix, baseChange_matrix, baseChange_matrix]
  rfl

private theorem action_natural (g : K →+* S) (t : Parameters R K m) :
    baseChange R hm hR hc g (actionAut R hm hR t) =
      actionAut R hm hR (mapParameters R g t) := by
  apply automorphismMatrix_injective R
  rw [baseChange_matrix, actionAut_matrix, actionAut_matrix, map_actionMatrix]

end

section

universe u v

variable {K : Type*} [CommRing K] {V : Type v} [Fintype V] [DecidableEq V]
variable {m : ℕ}
variable (R : V → V → Prop) [DecidableRel R]

open CategoryTheory

variable [Nonempty V] (hm : 2 ≤ m) (hR : ∀ v, ¬ R v v)
  (hc : ∀ v w, Relation.ReflTransGen R v w)

/-- The functor of actual linear graph-product automorphisms with entrywise base change. -/
def automorphismFunctor : CommRingCat.{u} ⥤ GrpCat.{max u v} where
  obj K := GrpCat.of (Automorphisms R K m)
  map g := GrpCat.ofHom (baseChange R hm hR hc g.hom)
  map_id K := GrpCat.hom_ext (baseChange_id (K := K) R hm hR hc)
  map_comp g j := GrpCat.hom_ext (baseChange_comp R hm hR hc g.hom j.hom)

/-- The coefficient description, as a group homomorphism on points. -/
def mapParametersHom {K : Type*} [CommRing K] {S : Type*} [CommRing S] (g : K →+* S) :
    letI := parameterGroup (K := K) R hm hR hc
    letI := parameterGroup (K := S) R hm hR hc
    Parameters R K m →* Parameters R S m := by
  letI := parameterGroup (K := K) R hm hR hc
  letI := parameterGroup (K := S) R hm hR hc
  exact (automorphismMulEquiv (K := S) R hm hR hc).symm.toMonoidHom.comp
    ((baseChange R hm hR hc g).comp (automorphismMulEquiv (K := K) R hm hR hc).toMonoidHom)

theorem mapParametersHom_apply {K : Type*} [CommRing K] {S : Type*} [CommRing S]
    (g : K →+* S) (t : Parameters R K m) :
    mapParametersHom R hm hR hc g t = mapParameters R g t := by
  change (automorphismEquiv R hm hR hc).symm (baseChange R hm hR hc g (actionAut R hm hR t)) = _
  rw [action_natural]
  exact (automorphismEquiv R hm hR hc).symm_apply_apply _

/-- The functor of a root and a partition with graph-indexed convolution. -/
def parameterFunctor : CommRingCat.{u} ⥤ GrpCat.{max u v} where
  obj K := by
    letI := parameterGroup (K := K) R hm hR hc
    exact GrpCat.of (Parameters R K m)
  map := by
    intro K S g
    letI := parameterGroup (K := K) R hm hR hc
    letI := parameterGroup (K := S) R hm hR hc
    exact GrpCat.ofHom (mapParametersHom R hm hR hc g.hom)
  map_id K := by
    let := parameterGroup (K := K) R hm hR hc
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro t
    change mapParametersHom R hm hR hc (RingHom.id K) t = t
    rw [mapParametersHom_apply, mapParameters_id]
  map_comp := by
    intro K S T g j
    let := parameterGroup (K := K) R hm hR hc
    let := parameterGroup (K := S) R hm hR hc
    let := parameterGroup (K := T) R hm hR hc
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro t
    change mapParametersHom R hm hR hc (j.hom.comp g.hom) t =
      mapParametersHom R hm hR hc j.hom (mapParametersHom R hm hR hc g.hom t)
    simp only [mapParametersHom_apply, mapParameters_comp]

/-- The classification is a natural isomorphism of group-valued functors on commutative rings. -/
def graphPointsIso :
    parameterFunctor.{u} R hm hR hc ≅ automorphismFunctor.{u} R hm hR hc :=
  NatIso.ofComponents (fun K => (automorphismMulEquiv (K := K) R hm hR hc).toGrpIso) (by
    intro K S g
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro t
    change Parameters R K m at t
    change actionAut R hm hR (mapParametersHom R hm hR hc g.hom t) =
      baseChange R hm hR hc g.hom (actionAut R hm hR t)
    rw [mapParametersHom_apply, action_natural])

end

open scoped Polynomial TensorProduct

section Constant
variable {K H S : Type*} [CommRing K] [Fintype H] [DecidableEq H]
  [CommRing S] [Algebra K S]

private abbrev Idempotents (H S : Type*) [Fintype H] [CommRing S] :=
  {e : H → S // CompleteOrthogonalIdempotents e}

private def delta (K : Type*) [CommRing K] (h : H) : H → K :=
  Pi.single (M := fun _ : H ↦ K) h 1

omit [DecidableEq H] in
private theorem weighted_sum (e : Idempotents H S) (a b : H → S) :
    (∑ i, a i * e.val i) * (∑ j, b j * e.val j) =
      ∑ i, (a i * b i) * e.val i := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [mul_mul_mul_comm, e.prop.idem i |>.eq]
  · intro j _ hji
    rw [mul_mul_mul_comm, e.prop.ortho hji.symm, mul_zero]
  · simp

/-- Evaluate a function on the finite index set using an idempotent partition. -/
def sumAlgHom (e : Idempotents H S) : (H → K) →ₐ[K] S where
  toFun a := ∑ i, algebraMap K S (a i) * e.val i
  map_zero' := by simp
  map_one' := by simpa using e.prop.complete
  map_add' a b := by simp [add_mul, Finset.sum_add_distrib]
  map_mul' a b := by
    simpa only [Pi.mul_apply, map_mul] using
      (weighted_sum e (fun i ↦ algebraMap K S (a i)) (fun i ↦ algebraMap K S (b i))).symm
  commutes' k := by
    change (∑ i, algebraMap K S k * e.val i) = algebraMap K S k
    rw [← Finset.mul_sum, e.prop.complete, mul_one]

private theorem sumAlgHom_delta (e : Idempotents H S) (i : H) :
    sumAlgHom (K := K) e (delta K i) = e.val i := by
  change (∑ j, algebraMap K S (Pi.single (M := fun _ : H ↦ K) i 1 j) * e.val j) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private theorem sum_delta (a : H → K) :
    (∑ i, algebraMap K (H → K) (a i) * delta K i) = a := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [delta]
  · intro i _ hij
    simp [delta, Pi.single_eq_of_ne hij.symm]
  · simp

private def constantPoints : ((H → K) →ₐ[K] S) ≃ Idempotents H S where
  toFun f := ⟨fun i ↦ f (delta K i),
    (CompleteOrthogonalIdempotents.single (fun _ : H ↦ K)).map f.toRingHom⟩
  invFun := sumAlgHom
  left_inv f := by
    apply AlgHom.ext
    intro a
    change (∑ i, algebraMap K S (a i) * f (delta K i)) = f a
    conv_rhs => rw [← sum_delta a, map_sum]
    simp only [map_mul, AlgHom.commutes]
  right_inv e := Subtype.ext (funext (sumAlgHom_delta e))

end Constant

section Roots
variable {K S : Type*} [CommRing K] [CommRing S] [Algebra K S]
  {n : ℕ} [NeZero n]

private abbrev powPoly (K : Type*) [CommRing K] (n : ℕ) : K[X] :=
  Polynomial.X ^ n - 1

/-- Points of the quotient by the scalar polynomial are roots of unity. -/
def rootPoints :
    (AdjoinRoot (powPoly K n) →ₐ[K] S) ≃ rootsOfUnity n S where
  toFun f := rootsOfUnity.mkOfPowEq (f (AdjoinRoot.root _)) (by
    simpa [powPoly, sub_eq_zero] using AdjoinRoot.aeval_algHom_eq_zero _ f)
  invFun ζ := AdjoinRoot.liftAlgHom _ (Algebra.ofId K S) ((ζ : Sˣ) : S) (by
    simpa [powPoly, sub_eq_zero] using (mem_rootsOfUnity' n (ζ : Sˣ)).mp ζ.prop)
  left_inv f := AdjoinRoot.algHom_ext (by simp)
  right_inv ζ := rootsOfUnity.coe_injective (by simp)

end Roots

section ConstantMultiplication
variable {K H S : Type*} [CommRing K] [Fintype H] [DecidableEq H] [Mul H]
  [CommRing S] [Algebra K S]

private def pullMultiplication : (H → K) →ₐ[K] H → H → K :=
  AlgHom.pi fun j ↦ AlgHom.pi fun i ↦ Pi.evalAlgHom K (fun _ : H ↦ K) (i * j)

private def constantComul : (H → K) →ₐ[K] ((H → K) ⊗[K] (H → K)) :=
  (Algebra.TensorProduct.piScalarRight K K (H → K) H).symm.toAlgHom.comp pullMultiplication

private theorem constantComul_delta (h : H) :
    (constantComul (K := K) (H := H)) (delta K h) =
      ∑ p : H × H, if p.1 * p.2 = h then delta K p.1 ⊗ₜ[K] delta K p.2 else 0 := by
  let equiv := Algebra.TensorProduct.piScalarRight K K (H → K) H
  apply equiv.injective
  have hleft : equiv ((constantComul (K := K) (H := H)) (delta K h)) =
      pullMultiplication (delta K h) :=
    equiv.apply_symm_apply _
  rw [hleft, map_sum]
  funext j i
  simp only [pullMultiplication, AlgHom.pi_apply, Pi.evalAlgHom_apply, Finset.sum_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · by_cases hij : i * j = h
      · subst h
        simp [delta, equiv]
      · simp [hij, delta]
    · intro b _ hb
      by_cases hib : i * b = h <;>
        simp [hib, equiv, delta, Pi.single_eq_of_ne hb.symm]
    · simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    by_cases hab : a * b = h <;>
      simp [hab, equiv, delta, Pi.single_eq_of_ne ha.symm]
  · simp

private def constantConvolution
    (f g : (H → K) →ₐ[K] S) : (H → K) →ₐ[K] S :=
  (Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _)).comp constantComul

end ConstantMultiplication

section ConstantGroup
variable {K H S : Type*} [CommRing K] [Fintype H] [DecidableEq H] [Group H]
  [CommRing S] [Algebra K S]

private theorem constantPoints_convolution (f g : (H → K) →ₐ[K] S) (h : H) :
    (constantPoints (constantConvolution f g)).val h =
      ∑ i : H, (constantPoints f).val i * (constantPoints g).val (i⁻¹ * h) := by
  change Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _)
    ((constantComul (K := K) (H := H)) (delta K h)) = _
  rw [constantComul_delta, map_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (i⁻¹ * h)]
  · simp [mul_inv_cancel_left, constantPoints]
  · intro j _ hj
    have hij : i * j ≠ h := fun he ↦ hj (eq_inv_mul_iff_mul_eq.mpr he)
    simp [hij]
  · simp

end ConstantGroup

section RootsMultiplication
variable {K S : Type*} [CommRing K] [CommRing S] [Algebra K S] {n : ℕ} [NeZero n]

omit [NeZero n] in
private theorem root_pow :
    (AdjoinRoot.root (powPoly K n)) ^ n = 1 := by
  simpa [powPoly, sub_eq_zero] using
    (AdjoinRoot.aeval_eq (f := powPoly K n) (powPoly K n)).trans AdjoinRoot.mk_self

private def rootComul :
    AdjoinRoot (powPoly K n) →ₐ[K] (AdjoinRoot (powPoly K n) ⊗[K] AdjoinRoot (powPoly K n)) :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId K _)
    (AdjoinRoot.root (powPoly K n) ⊗ₜ[K] AdjoinRoot.root (powPoly K n)) (by
      change Polynomial.aeval
        (AdjoinRoot.root (powPoly K n) ⊗ₜ[K] AdjoinRoot.root (powPoly K n)) (powPoly K n) = 0
      simp [powPoly, Algebra.TensorProduct.tmul_pow, root_pow, Algebra.TensorProduct.one_def])

private def rootConvolution (f g : AdjoinRoot (powPoly K n) →ₐ[K] S) :
    AdjoinRoot (powPoly K n) →ₐ[K] S :=
  (Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _)).comp rootComul

private theorem rootPoints_convolution (f g : AdjoinRoot (powPoly K n) →ₐ[K] S) :
    rootPoints (rootConvolution f g) = rootPoints f * rootPoints g := by
  apply rootsOfUnity.coe_injective
  change Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _)
    (rootComul (AdjoinRoot.root (powPoly K n))) = _
  simp [rootComul, rootPoints]

end RootsMultiplication

section ProductPoints
variable {K H S : Type*} [CommRing K] [Fintype H] [DecidableEq H]
  [CommRing S] [Algebra K S] {n : ℕ} [NeZero n]

private def factorPoints :
    ((AdjoinRoot (powPoly K n) ⊗[K] (H → K)) →ₐ[K] S) ≃
      rootsOfUnity n S × Idempotents H S where
  toFun f := (rootPoints (f.comp Algebra.TensorProduct.includeLeft),
    constantPoints (f.comp Algebra.TensorProduct.includeRight))
  invFun p := Algebra.TensorProduct.lift (rootPoints.symm p.1)
    (constantPoints.symm p.2) (fun _ _ ↦ Commute.all _ _)
  left_inv f := by
    apply Algebra.TensorProduct.ext
    · simp
    · simp only [Equiv.symm_apply_apply, Algebra.TensorProduct.lift_comp_includeRight]
      apply AlgHom.ext
      intro x
      rfl
  right_inv p := by
    apply Prod.ext
    · simp
    · simp

end ProductPoints

section Representation

open CategoryTheory

universe v

variable {V : Type v} [Fintype V] [DecidableEq V]
variable (R : V → V → Prop) [DecidableRel R]
variable (K : Type*) [CommRing K] {S T : Type*} [CommRing S] [Algebra K S]
  [CommRing T] [Algebra K T] {m : ℕ}

/-- The tensor product of the scalar-root and finite constant group coordinate algebras. -/
abbrev CoordinateRing (m : ℕ) :=
  AdjoinRoot (Polynomial.X ^ (m - 1) - 1 : K[X]) ⊗[K] (GraphAut R → K)

/-- Convolve the two restrictions separately, then lift them through the tensor product.
On the root generator the comultiplication is `z ↦ z ⊗ z`. On a characteristic function
of a graph automorphism it is the sum over ordered factorizations of that automorphism. -/
def coordinateConvolution (f g : CoordinateRing R K m →ₐ[K] S) :
    CoordinateRing R K m →ₐ[K] S := by
  classical
  exact Algebra.TensorProduct.lift
    (rootConvolution (f.comp Algebra.TensorProduct.includeLeft)
      (g.comp Algebra.TensorProduct.includeLeft))
    (constantConvolution (f.comp Algebra.TensorProduct.includeRight)
      (g.comp Algebra.TensorProduct.includeRight))
    (fun _ _ ↦ Commute.all _ _)

variable {K}
variable (hm : 2 ≤ m)

private def coordinateParameters : (CoordinateRing R K m →ₐ[K] S) ≃ Parameters R S m := by
  classical
  letI : NeZero (m - 1) := ⟨by omega⟩
  exact factorPoints

private theorem coordinateParameters_natural (g : S →ₐ[K] T)
    (f : CoordinateRing R K m →ₐ[K] S) :
    coordinateParameters R hm (g.comp f) =
      mapParameters R g.toRingHom (coordinateParameters R hm f) := by
  apply Prod.ext
  · apply rootsOfUnity.coe_injective
    rfl
  · apply Subtype.ext
    rfl

variable [Nonempty V] (hR : ∀ v, ¬ R v v)
  (hc : ∀ v w, Relation.ReflTransGen R v w)

/-- Evaluation of the two factors followed by the actual paired-product action. -/
def coordinatePointEquiv : (CoordinateRing R K m →ₐ[K] S) ≃ Automorphisms R S m :=
  (coordinateParameters R hm).trans (automorphismEquiv R hm hR hc)

theorem coordinatePointEquiv_natural (g : S →ₐ[K] T) (f : CoordinateRing R K m →ₐ[K] S) :
    coordinatePointEquiv R hm hR hc (g.comp f) =
      baseChange R hm hR hc g.toRingHom (coordinatePointEquiv R hm hR hc f) := by
  change actionAut R hm hR (coordinateParameters R hm (g.comp f)) =
    baseChange R hm hR hc g.toRingHom (actionAut R hm hR (coordinateParameters R hm f))
  rw [coordinateParameters_natural, action_natural]

private theorem coordinateParameters_convolution (f g : CoordinateRing R K m →ₐ[K] S) :
    letI := parameterGroup (K := S) R hm hR hc
    coordinateParameters R hm (coordinateConvolution R K f g) =
      coordinateParameters R hm f * coordinateParameters R hm g := by
  classical
  letI : NeZero (m - 1) := ⟨by omega⟩
  letI := parameterGroup (K := S) R hm hR hc
  rw [parameter_mul R hm hR hc]
  apply Prod.ext
  · change rootPoints ((coordinateConvolution R K f g).comp
      Algebra.TensorProduct.includeLeft) = rootPoints _ * rootPoints _
    unfold coordinateConvolution
    rw [Algebra.TensorProduct.lift_comp_includeLeft]
    exact rootPoints_convolution _ _
  · apply Subtype.ext
    funext σ
    change (constantPoints ((coordinateConvolution R K f g).comp
      Algebra.TensorProduct.includeRight)).val σ = convolution R _ _ σ
    unfold coordinateConvolution
    rw [Algebra.TensorProduct.lift_comp_includeRight']
    exact constantPoints_convolution
      (f.comp Algebra.TensorProduct.includeRight) (g.comp Algebra.TensorProduct.includeRight) σ

theorem coordinatePointEquiv_mul (f g : CoordinateRing R K m →ₐ[K] S) :
    coordinatePointEquiv R hm hR hc (coordinateConvolution R K f g) =
      coordinatePointEquiv R hm hR hc f * coordinatePointEquiv R hm hR hc g := by
  letI := parameterGroup (K := S) R hm hR hc
  change automorphismMulEquiv R hm hR hc
      (coordinateParameters R hm (coordinateConvolution R K f g)) =
    automorphismMulEquiv R hm hR hc (coordinateParameters R hm f) *
      automorphismMulEquiv R hm hR hc (coordinateParameters R hm g)
  rw [coordinateParameters_convolution R hm hR hc, map_mul]

/-- The same product over the integers represents the underlying functor on commutative rings. -/
def coordinatePointsIso :
    coyoneda.obj (Opposite.op (CommRingCat.of (CoordinateRing R ℤ m))) ≅
      automorphismFunctor.{v} R hm hR hc ⋙ forget GrpCat :=
  NatIso.ofComponents (fun S => Equiv.toIso
    (({ toFun := fun f => f.hom
        invFun := CommRingCat.ofHom
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } : (_ ⟶ S) ≃ (_ →+* S)).trans
      ((RingHom.equivIntAlgHom _ _).trans (coordinatePointEquiv R hm hR hc)))) (by
    intro S T g
    apply ConcreteCategory.hom_ext
    intro f
    exact coordinatePointEquiv_natural R hm hR hc g.hom.toIntAlgHom f.hom.toIntAlgHom)

end Representation

end D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphAutomorphismFunctor
