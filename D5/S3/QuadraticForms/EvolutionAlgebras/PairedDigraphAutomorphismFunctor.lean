/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphAutomorphismFunctor
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphAutomorphismFunctor
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Entrywise base change and an integral coordinate ring for paired digraph automorphisms. -/

import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.CategoryTheory.NatIso
import Mathlib.CategoryTheory.Yoneda
import Mathlib.RingTheory.Ideal.Quotient.Defs
import D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphRingPoints
import OmegaBuild.Commands

/-!
# Base change and representation of the paired digraph automorphism functor

Ring homomorphisms act entrywise on actual automorphism matrices.
The natural group-valued classification gives a polynomial presentation
of the functor's underlying points.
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

section Representation

open CategoryTheory MvPolynomial

universe u v

variable {V : Type v} [Fintype V] [DecidableEq V]
variable (R : V → V → Prop) [DecidableRel R]
variable (m : ℕ)

private abbrev PointPolynomial := MvPolynomial (Option (GraphAut R)) ℤ

private inductive PointRelation
  | root
  | total
  | orthogonal (σ τ : GraphAut R) (h : σ ≠ τ)

private def pointRelation : PointRelation R → PointPolynomial R
  | .root => X none ^ (m - 1) - 1
  | .total => (∑ σ : GraphAut R, X (some σ)) - 1
  | .orthogonal σ τ _ => X (some σ) * X (some τ)

private def pointIdeal : Ideal (PointPolynomial R) :=
  Ideal.span (Set.range (pointRelation R m))

/-- The integral coordinate ring with a root variable and a partition variable for each graph automorphism. -/
abbrev CoordinateRing := PointPolynomial R ⧸ pointIdeal R m

private abbrev coordVariable (i : Option (GraphAut R)) : CoordinateRing R m :=
  Ideal.Quotient.mk (pointIdeal R m) (X i)

private theorem relation_zero (r : PointRelation R) :
    Ideal.Quotient.mk (pointIdeal R m) (pointRelation R m r) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨r, rfl⟩)

variable {m} (hm : 2 ≤ m)

private def universalParameters : Parameters R (CoordinateRing R m) m := by
  let z := coordVariable R m none
  have hz : z ^ (m - 1) = 1 := by
    have h := relation_zero R m .root
    simp only [pointRelation, map_sub, map_pow, map_one, sub_eq_zero] at h
    exact h
  have hunit : IsUnit z := IsUnit.of_pow_eq_one hz (by omega)
  let root : rootsOfUnity (m - 1) (CoordinateRing R m) :=
    ⟨hunit.unit, (mem_rootsOfUnity' _ _).mpr (by rw [hunit.unit_spec, hz])⟩
  refine ⟨root, ⟨fun σ => coordVariable R m (some σ), ?_⟩⟩
  apply CompleteOrthogonalIdempotents.iff_ortho_complete.mpr
  constructor
  · intro σ τ h
    simpa only [pointRelation, map_mul] using relation_zero R m (.orthogonal σ τ h)
  · simpa only [pointRelation, map_sub, map_sum, map_one, sub_eq_zero] using
      relation_zero R m .total

private theorem universal_root :
    ((universalParameters R hm).1.val : CoordinateRing R m) = coordVariable R m none := by
  unfold universalParameters
  exact IsUnit.unit_spec _

variable {K : Type*} [CommRing K]

private def evaluateParameters (t : Parameters R K m) : CoordinateRing R m →+* K :=
  let values := Option.elim' (t.1.val : K) t.2.val
  let ev := eval₂Hom (Int.castRingHom K) values
  Ideal.Quotient.lift (pointIdeal R m) ev (by
    have h : pointIdeal R m ≤ RingHom.ker ev := Ideal.span_le.mpr (by
      rintro _ ⟨r, rfl⟩
      change ev (pointRelation R m r) = 0
      cases r with
      | root =>
        simp only [pointRelation, map_sub, map_pow, map_one, ev, eval₂Hom_X', values,
          Option.elim'_none, sub_eq_zero]
        exact (mem_rootsOfUnity' _ _).mp t.1.property
      | total =>
        simp only [pointRelation, map_sub, map_sum, map_one, ev, eval₂Hom_X', values,
          Option.elim'_some, sub_eq_zero]
        exact t.2.property.complete
      | orthogonal σ τ h =>
        simp only [pointRelation, map_mul, ev, eval₂Hom_X', values, Option.elim'_some]
        exact t.2.property.ortho h)
    exact fun _ hp => h hp)

private theorem evaluate_variable (t : Parameters R K m) (i : Option (GraphAut R)) :
    evaluateParameters R t (coordVariable R m i) = Option.elim' (t.1.val : K) t.2.val i := by
  change eval₂Hom (Int.castRingHom K) (Option.elim' (t.1.val : K) t.2.val) (X i) = _
  exact eval₂Hom_X' _ _ _

private theorem pointHom_ext {f g : CoordinateRing R m →+* K}
    (h : ∀ i, f (coordVariable R m i) = g (coordVariable R m i)) : f = g := by
  apply RingHom.ext
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change (f.comp (Ideal.Quotient.mk (pointIdeal R m))) p =
    (g.comp (Ideal.Quotient.mk (pointIdeal R m))) p
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro z
    simp
  · exact h

private def coordinatePointEquiv :
    (CoordinateRing R m →+* K) ≃ Parameters R K m where
  toFun f := mapParameters R f (universalParameters R hm)
  invFun := evaluateParameters R
  left_inv f := by
    apply pointHom_ext R
    intro i
    rw [evaluate_variable]
    cases i with
    | none =>
      change f ((universalParameters R hm).1.val : CoordinateRing R m) = _
      rw [universal_root]
    | some σ => rfl
  right_inv t := by
    apply Prod.ext
    · apply Subtype.ext
      apply Units.ext
      change evaluateParameters R t ((universalParameters R hm).1.val : CoordinateRing R m) = _
      rw [universal_root, evaluate_variable]
      rfl
    · apply Subtype.ext
      funext σ
      exact evaluate_variable R t (some σ)

variable [Nonempty V] (hR : ∀ v, ¬ R v v)
  (hc : ∀ v w, Relation.ReflTransGen R v w)

/-- The underlying automorphism functor is represented by the displayed coordinate ring. -/
def coordinatePointsIso :
    coyoneda.obj (Opposite.op (CommRingCat.of (CoordinateRing R m))) ≅
      automorphismFunctor.{v} R hm hR hc ⋙ forget GrpCat :=
  NatIso.ofComponents (fun K => Equiv.toIso
    (({ toFun := fun f => f.hom
        invFun := CommRingCat.ofHom
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } : (_ ⟶ K) ≃ (_ →+* K)).trans
      ((coordinatePointEquiv R hm).trans (automorphismEquiv R hm hR hc)))) (by
    intro K S g
    apply ConcreteCategory.hom_ext
    intro f
    change actionAut R hm hR (mapParameters R (g.hom.comp f.hom) (universalParameters R hm)) =
      baseChange R hm hR hc g.hom (actionAut R hm hR (mapParameters R f.hom (universalParameters R hm)))
    rw [action_natural, mapParameters_comp])

end Representation

end D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphAutomorphismFunctor
