/- GID: D5/S3/VertexAlgebra/Lattice/Orbifold/InducedVacuumBranching
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Lattice/Orbifold/InducedVacuumBranching
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Induced-vacuum evaluation transports the actual lattice modes and grades. -/

import D5.S3.VertexAlgebra.LatticeActualLZeroGrading
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RepresentationTheory.Induced
import Mathlib.RepresentationTheory.Invariants
import OmegaBuild.Commands

/-!
The identity sector in Evans–Gannon, arXiv:1804.11145, (3.5) has
representation `Ind_K^G 1`. Evaluation at the induced unit identifies its
multiplicity space in the lattice carrier with the subgroup-fixed states,
with their actual modes and, for a grading-preserving action, their grades.
Equivariant coset coordinates on the neutral algebra give the same fixed
space by evaluation at the identity-coset idempotent.
-/

compile_only_with_mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.VertexAlgebra.Lattice.Orbifold.InducedVacuumBranching

open CategoryTheory Module
open LatticeGeneratingFieldLocality (LatticeData Carrier)
open LatticeAllStateField (Y)
open LatticePositiveEnergy (grade positive_actual_mode_grade)
open scoped VertexOperator

noncomputable section

section Modes

variable {G : Type*} [Group G]
  (D : LatticeData) (K : Subgroup G) (ρ : Representation ℂ G (Carrier D))
  (hmode : ∀ (g : G) (a b : Carrier D) (q : ℤ),
    ρ g (((Y D a)[[q]]) b) = ((Y D (ρ g a))[[q]]) (ρ g b))

private def modeRepHom (a : ρ.invariants) (q : ℤ) : Rep.of ρ ⟶ Rep.of ρ :=
  Rep.ofHom ⟨(Y D (a : Carrier D))[[q]], fun g => LinearMap.ext fun b => by
    change ((Y D (a : Carrier D))[[q]]) (ρ g b) = ρ g (((Y D (a : Carrier D))[[q]]) b)
    simpa only [a.property g] using (hmode g (a : Carrier D) b q).symm⟩

/-- A `G`-fixed state's actual lattice mode restricted to `V^K`. -/
def invariantMode (a : ρ.invariants) (q : ℤ) :
    Module.End ℂ ↥(Representation.invariants (ρ.comp K.subtype)) :=
  ((Y D (a : Carrier D))[[q]]).restrict
    (p := Representation.invariants (ρ.comp K.subtype))
    (q := Representation.invariants (ρ.comp K.subtype)) fun b hb k => by
      have hkb : ρ (k : G) b = b := hb k
      change ρ (k : G) (((Y D (a : Carrier D))[[q]]) b) = ((Y D (a : Carrier D))[[q]]) b
      simpa only [a.property (k : G), hkb] using hmode (k : G) (a : Carrier D) b q

end Modes

section InducedEvaluation

variable {G : Type} [Group G]

local notation "IndTrivial" K => Rep.ind (Subgroup.subtype K) (Rep.trivial ℂ ↥K ℂ)
local notation "inducedUnit" K =>
  Representation.IndV.mk (Subgroup.subtype K) (Representation.trivial ℂ ↥K ℂ) 1 (1 : ℂ)

private def trivialHomToInvariants {H : Type} [Group H] (B : Rep ℂ H) :
    (Rep.trivial ℂ H ℂ ⟶ B) ≃ₗ[ℂ] ↥B.ρ.invariants where
  toEquiv := ((Rep.invariantsAdjunction ℂ H).homEquiv (ModuleCat.of ℂ ℂ) B).trans
    ((ModuleCat.homLinearEquiv (R := ℂ) (S := ℂ)).trans
      (LinearMap.ringLmapEquivSelf ℂ ℂ ↥B.ρ.invariants)).toEquiv
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

variable (D : LatticeData) (K : Subgroup G) (ρ : Representation ℂ G (Carrier D))

/-- Evaluation at the class of `1 ⊗ 1` identifies the actual induced-vacuum
multiplicity space with the states fixed by `K`. -/
def evaluate : ((IndTrivial K) ⟶ Rep.of ρ) ≃ₗ[ℂ]
    ↥(Representation.invariants (ρ.comp K.subtype)) :=
  (Rep.indResHomEquiv K.subtype (Rep.trivial ℂ K ℂ) (Rep.of ρ)).trans
    (trivialHomToInvariants (Rep.res K.subtype (Rep.of ρ)))

/-- The induction and invariants adjunctions evaluate at the induced unit. -/
@[simp] theorem evaluate_apply (f : (IndTrivial K) ⟶ Rep.of ρ) :
    (evaluate D K ρ f : Carrier D) = f.hom (inducedUnit K) := rfl

variable (hmode : ∀ (g : G) (a b : Carrier D) (q : ℤ),
    ρ g (((Y D a)[[q]]) b) = ((Y D (ρ g a))[[q]]) (ρ g b))

/-- A fixed state's actual mode acts on the multiplicity space by postcomposition. -/
def postcompMode (a : ρ.invariants) (q : ℤ) : Module.End ℂ ((IndTrivial K) ⟶ Rep.of ρ) :=
  Linear.rightComp ℂ (IndTrivial K) (modeRepHom D ρ hmode a q)

/-- Evaluation intertwines postcomposition with the actual mode on the fixed lattice carrier. -/
theorem evaluate_postcompMode (a : ρ.invariants) (q : ℤ) (f : (IndTrivial K) ⟶ Rep.of ρ) :
    evaluate D K ρ (postcompMode D K ρ hmode a q f) =
      invariantMode D K ρ hmode a q (evaluate D K ρ f) := by
  apply Subtype.ext
  rfl

/-- The weight of the evaluated state detects whether the whole image of the
intertwiner lands in that grade. In particular this applies to weight two. -/
theorem evaluate_mem_grade_iff
    (hgrade : ∀ (g : G) (n : ℤ) (v : Carrier D), v ∈ grade D n → ρ g v ∈ grade D n)
    (f : (IndTrivial K) ⟶ Rep.of ρ) (n : ℤ) :
    (evaluate D K ρ f : Carrier D) ∈ grade D n ↔
      ∀ x : IndTrivial K, f.hom x ∈ grade D n := by
  rw [evaluate_apply]
  refine ⟨fun hu => ?_, fun hf => hf (inducedUnit K)⟩
  have hzero : (grade D n).mkQ.comp f.hom.toLinearMap = 0 := by
    apply Representation.IndV.hom_ext (φ := K.subtype) (ρ := Representation.trivial ℂ K ℂ)
    intro g
    apply LinearMap.ext_ring
    change (grade D n).mkQ (f.hom
      (Representation.IndV.mk K.subtype (Representation.trivial ℂ K ℂ) g 1)) = 0
    have hcomm := Rep.hom_comm_apply f g⁻¹ (inducedUnit K)
    change f.hom (Representation.ind K.subtype (Representation.trivial ℂ K ℂ) g⁻¹
      (inducedUnit K)) = ρ g⁻¹ (f.hom (inducedUnit K)) at hcomm
    rw [Representation.ind_mk, inv_inv, one_mul] at hcomm
    rw [hcomm, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hgrade g⁻¹ n _ hu
  intro x
  exact (Submodule.Quotient.mk_eq_zero (grade D n)).mp (LinearMap.congr_fun hzero x)

/-- The actual mode shifts the multiplicity grading by the ordinary lattice mode law. -/
theorem postcompMode_mem_grade
    (hD : Matrix.PosDef (D.G.map (Int.cast : ℤ → ℝ)))
    (hgrade : ∀ (g : G) (n : ℤ) (v : Carrier D), v ∈ grade D n → ρ g v ∈ grade D n)
    (a : ρ.invariants) (f : (IndTrivial K) ⟶ Rep.of ρ) (m n q : ℤ)
    (ha : (a : Carrier D) ∈ grade D m) (hf : ∀ x : IndTrivial K, f.hom x ∈ grade D n) :
    ∀ x : IndTrivial K, (postcompMode D K ρ hmode a q f).hom x ∈ grade D (m + n - q - 1) := by
  apply (evaluate_mem_grade_iff D K ρ hgrade
    (postcompMode D K ρ hmode a q f) (m + n - q - 1)).mp
  rw [evaluate_postcompMode]
  exact positive_actual_mode_grade D hD m n q (a : Carrier D) (evaluate D K ρ f)
    ha ((evaluate_mem_grade_iff D K ρ hgrade f n).mpr hf)

end InducedEvaluation

variable {G : Type*} [Group G]
  (D : LatticeData) (K : Subgroup G) (ρ : Representation ℂ G (Carrier D))
  (hmode : ∀ (g : G) (a b : Carrier D) (q : ℤ),
    ρ g (((Y D a)[[q]]) b) = ((Y D (ρ g a))[[q]]) (ρ g b))

/-- The left coset representation, acting by pullback along inverse translation. -/
def cosetFunctions (K : Subgroup G) : Representation ℂ G ((G ⧸ K) → ℂ) where
  toFun g := LinearMap.funLeft ℂ ℂ (fun q : G ⧸ K => g⁻¹ • q)
  map_one' := by
    apply LinearMap.ext
    intro f
    funext q
    change f ((1 : G)⁻¹ • q) = f q
    rw [inv_one, one_smul]
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    funext q
    change f ((g * h)⁻¹ • q) = f (h⁻¹ • (g⁻¹ • q))
    rw [mul_inv_rev, mul_smul]

/-- The characteristic function of a left coset. -/
def cosetDelta (K : Subgroup G) (q : G ⧸ K) : (G ⧸ K) → ℂ := by
  classical
  exact fun r => if r = q then 1 else 0

/-- The delta agrees with the point mass in the neutral coset coordinates. -/
theorem cosetDelta_eq_single (K : Subgroup G) [DecidableEq (G ⧸ K)] (q : G ⧸ K) :
    cosetDelta K q = Pi.single q 1 := by
  funext r
  unfold cosetDelta
  by_cases hr : r = q
  · subst r
    rw [Pi.single_eq_same, ite_eq_left rfl]
  · rw [Pi.single_eq_of_ne hr, ite_eq_right hr]

private theorem cosetFunctions_delta (g : G) (q : G ⧸ K) :
    cosetFunctions K g (cosetDelta K q) = cosetDelta K (g • q) := by
  funext r
  change cosetDelta K q (g⁻¹ • r) = cosetDelta K (g • q) r
  have h : g⁻¹ • r = q ↔ r = g • q := by rw [smul_eq_iff_eq_inv_smul, inv_inv]
  unfold cosetDelta
  by_cases hr : r = g • q
  · rw [ite_eq_left (h.mpr hr), ite_eq_left hr]
  · rw [ite_eq_right (fun he => hr (h.mp he)), ite_eq_right hr]

/-- The fixed state's orbit descends to the left cosets because the state is fixed by `K`. -/
private def cosetOrbit (v : Representation.invariants (ρ.comp K.subtype)) :
    (G ⧸ K) → Carrier D :=
  Quotient.lift (fun g => ρ g (v : Carrier D)) fun x y h => by
    let k : K := ⟨x⁻¹ * y, QuotientGroup.leftRel_apply.mp h⟩
    have hxy : x * (k : G) = y := by
      change x * (x⁻¹ * y) = y
      rw [← mul_assoc, mul_inv_cancel, one_mul]
    calc
      ρ x (v : Carrier D) = ρ x (ρ (k : G) (v : Carrier D)) :=
        congrArg (ρ x) (v.property k).symm
      _ = ρ (x * (k : G)) (v : Carrier D) :=
        (LinearMap.congr_fun (map_mul ρ x (k : G)) (v : Carrier D)).symm
      _ = ρ y (v : Carrier D) := congrArg (fun g => ρ g (v : Carrier D)) hxy

private theorem cosetOrbit_smul (v : Representation.invariants (ρ.comp K.subtype))
    (g : G) (q : G ⧸ K) :
    cosetOrbit D K ρ v (g • q) = ρ g (cosetOrbit D K ρ v q) := by
  refine QuotientGroup.induction_on q fun x => ?_
  change ρ (g * x) (v : Carrier D) = ρ g (ρ x (v : Carrier D))
  exact LinearMap.congr_fun (map_mul ρ g x) (v : Carrier D)

section NeutralEvaluation

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- The complex representation underlying the action on the neutral algebra. -/
abbrev neutralRep (η : G →* (A ≃ₐ[ℂ] A)) : Rep ℂ G :=
  Rep.of ((AlgEquiv.toLinearMapHom ℂ A).comp η)

variable (η : G →* (A ≃ₐ[ℂ] A)) (coord : A ≃ₐ[ℂ] ((G ⧸ K) → ℂ))
  (hCoord : ∀ (g : G) (a : A) (q : G ⧸ K), coord (η g a) q = coord a (g⁻¹ • q))

local notation "NeutralHom" => Representation.IntertwiningMap (Rep.ρ (neutralRep η)) ρ

private def neutralDelta (q : G ⧸ K) : A := coord.symm (cosetDelta K q)

include hCoord in
private theorem neutralDelta_smul (g : G) (q : G ⧸ K) :
    η g (neutralDelta K coord q) = neutralDelta K coord (g • q) := by
  apply coord.injective
  funext r
  rw [hCoord]
  simp only [neutralDelta, coord.apply_symm_apply]
  change cosetFunctions K g (cosetDelta K q) r = cosetDelta K (g • q) r
  exact congrFun (cosetFunctions_delta K g q) r

include hCoord in
private theorem neutralHom_delta (f : NeutralHom) (g : G) :
    f (neutralDelta K coord (QuotientGroup.mk g)) =
      ρ g (f (neutralDelta K coord (QuotientGroup.mk 1))) := by
  have h := f.isIntertwining _ _ g (neutralDelta K coord (QuotientGroup.mk 1))
  change f (η g (neutralDelta K coord (QuotientGroup.mk 1))) = _ at h
  rwa [neutralDelta_smul K η coord hCoord, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at h

variable [Finite (G ⧸ K)]

local instance cosetFintype : Fintype (G ⧸ K) := Fintype.ofFinite _

private def neutralBasis : Basis (G ⧸ K) ℂ A :=
  (Pi.basisFun ℂ (G ⧸ K)).map coord.symm.toLinearEquiv

private theorem neutralBasis_apply (q : G ⧸ K) :
    neutralBasis K coord q = neutralDelta K coord q := by
  classical
  simp only [neutralBasis, Basis.map_apply, Pi.basisFun_apply, neutralDelta,
    AlgEquiv.coe_toLinearEquiv, cosetDelta_eq_single]

private def extendNeutral (v : Representation.invariants (ρ.comp K.subtype)) :
    NeutralHom := by
  let b := neutralBasis K coord
  let F := b.constr ℂ (cosetOrbit D K ρ v)
  refine ⟨F, fun g => b.ext fun q => ?_⟩
  change F (η g (b q)) = ρ g (F (b q))
  have h : η g (b q) = b (g • q) := by
    simp only [b, neutralBasis_apply, neutralDelta_smul K η coord hCoord]
  rw [h]
  simp only [F, Basis.constr_basis, cosetOrbit_smul]

private theorem extendNeutral_delta (v : Representation.invariants (ρ.comp K.subtype))
    (q : G ⧸ K) :
    extendNeutral D K ρ η coord hCoord v (neutralDelta K coord q) = cosetOrbit D K ρ v q := by
  rw [← neutralBasis_apply K coord q]
  exact (neutralBasis K coord).constr_basis ℂ (cosetOrbit D K ρ v) q

/-- Equivariant maps from the neutral algebra to the lattice carrier are identified
with the subgroup-fixed states by evaluation at the identity-coset idempotent. -/
def evaluateNeutral : NeutralHom ≃ₗ[ℂ]
    ↥(Representation.invariants (ρ.comp K.subtype)) where
  toFun f := ⟨f (neutralDelta K coord (QuotientGroup.mk 1)), fun k => by
    have hk : (QuotientGroup.mk (k : G) : G ⧸ K) = QuotientGroup.mk 1 :=
      QuotientGroup.eq.mpr (by simp [K.inv_mem k.property])
    have h := neutralHom_delta D K ρ η coord hCoord f (k : G)
    rw [hk] at h
    exact h.symm⟩
  invFun := extendNeutral D K ρ η coord hCoord
  left_inv f := by
    apply Representation.IntertwiningMap.ext
    apply (neutralBasis K coord).ext
    intro q
    refine QuotientGroup.induction_on q fun g => ?_
    simp only [neutralBasis_apply, Representation.IntertwiningMap.toLinearMap_apply]
    rw [extendNeutral_delta]
    exact (neutralHom_delta D K ρ η coord hCoord f g).symm
  right_inv v := by
    apply Subtype.ext
    change extendNeutral D K ρ η coord hCoord v (neutralDelta K coord (QuotientGroup.mk 1)) =
      (v : Carrier D)
    rw [extendNeutral_delta]
    exact LinearMap.congr_fun (map_one ρ) (v : Carrier D)
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

@[simp] theorem evaluateNeutral_apply (f : NeutralHom) :
    (evaluateNeutral D K ρ η coord hCoord f : Carrier D) =
      f (coord.symm (cosetDelta K (QuotientGroup.mk 1))) := rfl

/-- The inverse sends the idempotent of `gK` to the translate of the fixed state by `g`. -/
theorem evaluateNeutral_symm_apply (v : Representation.invariants (ρ.comp K.subtype)) (g : G) :
    (evaluateNeutral D K ρ η coord hCoord).symm v
      (coord.symm (cosetDelta K (QuotientGroup.mk g))) = ρ g (v : Carrier D) :=
  extendNeutral_delta D K ρ η coord hCoord v (QuotientGroup.mk g)

/-- A fixed state's actual mode acts on maps out of the neutral algebra by postcomposition. -/
def neutralPostcompMode (a : ρ.invariants) (q : ℤ) :
    Module.End ℂ NeutralHom :=
  Representation.IntertwiningMap.llcomp (neutralRep η).ρ ρ ρ (modeRepHom D ρ hmode a q).hom

/-- Evaluation at the neutral idempotent intertwines postcomposition by modes
with the actual modes on the subgroup-fixed lattice states. -/
theorem evaluateNeutral_postcompMode (a : ρ.invariants) (q : ℤ) (f : NeutralHom) :
    evaluateNeutral D K ρ η coord hCoord (neutralPostcompMode D ρ hmode η a q f) =
      invariantMode D K ρ hmode a q (evaluateNeutral D K ρ η coord hCoord f) := by
  apply Subtype.ext
  rfl

/-- The neutral intertwiner has image in grade `n` exactly when its evaluated
fixed state lies in grade `n`. -/
theorem evaluateNeutral_mem_grade_iff
    (hgrade : ∀ (g : G) (n : ℤ) (v : Carrier D), v ∈ grade D n → ρ g v ∈ grade D n)
    (f : NeutralHom) (n : ℤ) :
    (evaluateNeutral D K ρ η coord hCoord f : Carrier D) ∈ grade D n ↔
      ∀ x : A, f x ∈ grade D n := by
  rw [evaluateNeutral_apply]
  constructor
  · intro hv x
    have hb (q : G ⧸ K) : f (neutralBasis K coord q) ∈ grade D n := by
      refine QuotientGroup.induction_on q fun g => ?_
      rw [neutralBasis_apply, neutralHom_delta D K ρ η coord hCoord]
      exact hgrade g n _ hv
    rw [← (neutralBasis K coord).sum_repr x, map_sum]
    exact (grade D n).sum_mem fun q _ => by
      rw [map_smul]
      exact (grade D n).smul_mem _ (hb q)
  · intro hf
    exact hf _

/-- The actual mode shifts the grading of the full image of a neutral intertwiner. -/
theorem neutralPostcompMode_mem_grade
    (hD : Matrix.PosDef (D.G.map (Int.cast : ℤ → ℝ)))
    (a : ρ.invariants) (f : NeutralHom) (m n q : ℤ)
    (ha : (a : Carrier D) ∈ grade D m) (hf : ∀ x : A, f x ∈ grade D n) :
    ∀ x : A, neutralPostcompMode D ρ hmode η a q f x ∈ grade D (m + n - q - 1) := by
  intro x
  exact positive_actual_mode_grade D hD m n q (a : Carrier D) (f x) ha (hf x)

end NeutralEvaluation

#print axioms evaluate
#print axioms evaluate_postcompMode
#print axioms evaluate_mem_grade_iff
#print axioms postcompMode_mem_grade
#print axioms cosetDelta_eq_single
#print axioms evaluateNeutral
#print axioms evaluateNeutral_apply
#print axioms evaluateNeutral_symm_apply
#print axioms evaluateNeutral_postcompMode
#print axioms evaluateNeutral_mem_grade_iff
#print axioms neutralPostcompMode_mem_grade

end
end D5.S3.VertexAlgebra.Lattice.Orbifold.InducedVacuumBranching
