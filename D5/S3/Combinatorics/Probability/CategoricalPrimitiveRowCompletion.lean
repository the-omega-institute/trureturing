/- GID: D5/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalPrimitiveRowCompletion
   mirror-E: none(waiver:primitive-row-completion)
   anchors: []
   utility: none
   digest: Integral primitive row completion by a split functional and free PID kernel. -/
import D5.S3.Combinatorics.Probability.CategoricalStripeVertexGeometry
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.NumberTheory.FrobeniusNumber

set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalPrimitiveRowCompletion
open scoped BigOperators
open Matrix
open D5.S3.Combinatorics.Probability.CategoricalPrimitiveFacetDescent
open D5.S3.Combinatorics.Probability.CategoricalStripeVertexGeometry
open D5.S3.Combinatorics.Probability.CategoricalVertexDenominator
open Set

variable {k : ℕ}

/-- Intrinsic primitive integer row, with gcd of absolute coordinates one. -/
def PrimitiveRow (r : Fin (k+1)→ℤ) : Prop :=
  Nat.setGcd (Set.range (fun i => (r i).natAbs))=1

/-- Primitive integer coordinates admit an actual integer Bezout vector. -/
theorem primitive_row_bezout (r : Fin (k+1)→ℤ) (hr : PrimitiveRow r) :
    ∃ u : Fin (k+1)→ℤ, r ⬝ᵥ u=1 := by
  classical
  let a := fun i => (r i).natAbs
  have H := Nat.span_singleton_setGcd (Set.range a)
  change Nat.setGcd (Set.range a)=1 at hr
  rw [hr] at H
  have hOne : (1:ℤ)∈Submodule.span ℤ (Set.range (fun i => (a i:ℤ))) := by
    have hImage : ((↑) : ℕ→ℤ) '' Set.range a = Set.range (fun i => (a i:ℤ)) := by
      ext x; simp [Set.mem_image,Set.mem_range]
    rw [hImage] at H
    change (1:ℤ)∈Ideal.span (Set.range (fun i => (a i:ℤ)))
    rw [← H]
    exact Ideal.subset_span (by simp)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hOne
  let u := fun i => if 0≤r i then c i else -c i
  refine ⟨u,?_⟩
  calc
    r ⬝ᵥ u = ∑ i,c i*(a i:ℤ) := by
      unfold dotProduct
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : 0≤r i
      · have ha : (a i:ℤ)=r i := Int.natAbs_of_nonneg hi
        simp [u,hi,ha,mul_comm]
      · have ha : (a i:ℤ)=-r i := by
          dsimp [a]
          have H' := Int.natAbs_of_nonneg (show 0≤-r i by omega)
          rwa [Int.natAbs_neg] at H'
        simp [u,hi,ha]; ring
    _ = 1 := hc

/-- Integral linear functional represented by a row. -/
def rowMap (r : Fin (k+1)→ℤ) : (Fin (k+1)→ℤ)→ₗ[ℤ] ℤ where
  toFun u := r ⬝ᵥ u
  map_add' x y := by simp [dotProduct,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [dotProduct,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- Explicit split of a surjective row functional by its Bezout vector. -/
def rowSplit (F : (Fin (k+1)→ℤ)→ₗ[ℤ] ℤ) (u : Fin (k+1)→ℤ) (hu : F u=1) :
    (Fin (k+1)→ℤ) ≃ₗ[ℤ] ℤ × F.ker where
  toFun v := (F v, ⟨v-(F v) • u, by
    change F (v-(F v) • u)=0
    rw [map_sub,map_smul,hu]
    simp⟩)
  invFun z := z.1 • u + z.2.1
  left_inv v := by simp
  right_inv z := by
    rcases z with ⟨a,y⟩
    have hy : F y.1=0 := y.2
    have H : F (a • u+y.1)=a := by
      rw [map_add,map_smul,hu,hy]
      simp
    apply Prod.ext
    · exact H
    · apply Subtype.ext
      change a • u+y.1-F (a • u+y.1) • u=y.1
      rw [H]
      abel
  map_add' x y := by
    apply Prod.ext
    · exact map_add F x y
    · apply Subtype.ext
      change x+y-F (x+y) • u=(x-F x • u)+(y-F y • u)
      rw [map_add,add_smul]
      abel
  map_smul' a x := by
    apply Prod.ext
    · exact map_smul F a x
    · apply Subtype.ext
      change a • x-F (a • x) • u=a • (x-F x • u)
      rw [map_smul,smul_sub,smul_smul]
      rfl

/-- Standard finite coordinate split, keeping the first coordinate as the
first product factor. -/
def coordinateSplit : (Fin (k+1)→ℤ) ≃ₗ[ℤ] ℤ × (Fin k→ℤ) where
  toFun v := (v 0,Fin.tail v)
  invFun z := Fin.cons z.1 z.2
  left_inv := Fin.cons_self_tail
  right_inv z := by rcases z; simp
  map_add' x y := by rfl
  map_smul' a x := by rfl

/-- Kernel of a split primitive row is free of exactly one smaller rank over
the integers, using the PID torsion-free finite-module basis theorem. -/
theorem split_row_kernel_basis (F : (Fin (k+1)→ℤ)→ₗ[ℤ] ℤ)
    (u : Fin (k+1)→ℤ) (hu : F u=1) :
    Nonempty (Module.Basis (Fin k) ℤ F.ker) := by
  have hk : Module.finrank ℤ F.ker=k := by
    have H := (rowSplit F u hu).finrank_eq
    rw [Module.finrank_prod,Module.finrank_self,Module.finrank_fin_fun] at H
    omega
  let b := (Module.Free.chooseBasis ℤ F.ker).reindex
    (Fintype.equivFinOfCardEq ((Module.finrank_eq_card_chooseBasisIndex ℤ F.ker).symm.trans hk))
  exact ⟨b⟩

/-- Every primitive integer row extends to an integral unimodular coordinate
system. The two actual integer matrices are inverse on both sides, and the
row is the first standard coordinate after the transformation. -/
theorem primitive_row_coordinate_completion (r : Fin (k+1)→ℤ) (hr : PrimitiveRow r) :
    ∃ T S : Matrix (Fin (k+1)) (Fin (k+1)) ℤ, T*S=1 ∧ S*T=1 ∧
      r ᵥ* T=Fin.cons 1 (fun _ => 0) := by
  classical
  obtain ⟨u,hu⟩ := primitive_row_bezout r hr
  let F := rowMap r
  obtain ⟨b⟩ := split_row_kernel_basis F u hu
  let E := (rowSplit F u hu) ≪≫ₗ
    ((LinearEquiv.refl ℤ ℤ).prodCongr b.equivFun) ≪≫ₗ
    (coordinateSplit (k:=k)).symm
  have hE (v : Fin (k+1)→ℤ) : (E v) 0=F v := by rfl
  let T := E.symm.toLinearMap.toMatrix'
  let S := E.toLinearMap.toMatrix'
  refine ⟨T,S,?_,?_,?_⟩
  · have H : E.symm.toLinearMap.comp E.toLinearMap=LinearMap.id := by
      apply LinearMap.ext; intro v; exact E.symm_apply_apply v
    change E.symm.toLinearMap.toMatrix'*E.toLinearMap.toMatrix'=1
    rw [← LinearMap.toMatrix'_comp,H,LinearMap.toMatrix'_id]
  · have H : E.toLinearMap.comp E.symm.toLinearMap=LinearMap.id := by
      apply LinearMap.ext; intro v; exact E.apply_symm_apply v
    change E.toLinearMap.toMatrix'*E.symm.toLinearMap.toMatrix'=1
    rw [← LinearMap.toMatrix'_comp,H,LinearMap.toMatrix'_id]
  · have hEval (x : Fin (k+1)→ℤ) : (r ᵥ* T) ⬝ᵥ x=x 0 := by
      rw [← dotProduct_mulVec]
      change F (T *ᵥ x)=x 0
      change F (E.symm.toLinearMap.toMatrix' *ᵥ x)=x 0
      rw [LinearMap.toMatrix'_mulVec,← hE]
      simp
    funext i
    have H := hEval (Pi.single i (1:ℤ))
    simp only [dotProduct,Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true] at H
    cases i using Fin.cases
    · simpa using H
    · simpa [Ne.symm (Fin.succ_ne_zero _)] using H

/-- Exact primitive-facet grid equivalence from the primitive row condition,
rather than an assumed coordinate completion. -/
theorem primitive_row_grid_descent {I : Type*} (g : I→Fin (k+1)→ℤ) (l : I→ℤ)
    (pivot : I) (hp : PrimitiveRow (g pivot)) :
    ∃ T S : Matrix (Fin (k+1)) (Fin (k+1)) ℤ, T*S=1 ∧ S*T=1 ∧
      transformed g T pivot=Fin.cons 1 (fun _ => 0) ∧
      ∀ m b : ℤ,
        (∃ q : Fin (k+1)→ℤ, StripeGrid g l m q ∧ g pivot ⬝ᵥ q=m*b) ↔
        ∃ q : Fin k→ℤ, StripeGrid (projected g T) (restrictedLower g T l b) m q := by
  obtain ⟨T,S,hTS,hST,hp'⟩ := primitive_row_coordinate_completion (g pivot) hp
  exact ⟨T,S,hTS,hST,hp',fun m b => primitive_facet_grid_iff g T S hTS pivot hp' l m b⟩

/-- Real affine coordinate chart on an integral primitive supporting hyperplane. -/
def realFacetLift (T : Matrix (Fin (k+1)) (Fin (k+1)) ℤ) (b : ℤ) (x : Fin k→ℝ) :
    Fin (k+1)→ℝ := (T.map (Int.castRingHom ℝ)) *ᵥ Fin.cons (b:ℝ) x

private theorem realFacetLift_continuous (T : Matrix (Fin (k+1)) (Fin (k+1)) ℤ) (b : ℤ) :
    Continuous (realFacetLift T b) := by
  unfold realFacetLift
  apply continuous_pi
  intro i
  simp only [mulVec,dotProduct]
  apply continuous_finsetSum
  intro j _
  cases j using Fin.cases with
  | zero => simpa using continuous_const
  | succ j => exact continuous_const.mul (continuous_apply j)

/-- Exact real affine stripe evaluation agrees with the integer lower endpoint
translation used by the native grid map. -/
theorem real_facet_stripe_iff {I : Type*} (g : I→Fin (k+1)→ℤ) (l : I→ℤ)
    (T : Matrix (Fin (k+1)) (Fin (k+1)) ℤ) (b : ℤ) (x : Fin k→ℝ) :
    RealStripe g l (realFacetLift T b x) ↔
      RealStripe (projected g T) (restrictedLower g T l b) x := by
  have hEval (i : I) : rowFunctional g i (realFacetLift T b x) =
      (transformed g T i 0:ℝ)*(b:ℝ) + rowFunctional (projected g T) i x := by
    change (fun j => (g i j:ℝ)) ⬝ᵥ (T.map (Int.castRingHom ℝ)) *ᵥ Fin.cons (b:ℝ) x = _
    rw [dotProduct_mulVec]
    have H : (fun j => (g i j:ℝ)) ᵥ* T.map (Int.castRingHom ℝ) =
        fun j => (transformed g T i j:ℝ) := by
      funext j
      simp [transformed,vecMul,dotProduct,Matrix.map_apply]
    rw [H]
    simp [dotProduct,Fin.sum_univ_succ,rowFunctional,projected]
  constructor <;> intro h i
  · have H := h i
    change (l i:ℝ)≤rowFunctional g i (realFacetLift T b x) ∧
      rowFunctional g i (realFacetLift T b x)≤(l i:ℝ)+1 at H
    rw [hEval] at H
    change (restrictedLower g T l b i:ℝ)≤rowFunctional (projected g T) i x ∧
      rowFunctional (projected g T) i x≤(restrictedLower g T l b i:ℝ)+1
    simp only [restrictedLower,Int.cast_sub,Int.cast_mul]
    constructor <;> linarith [H.1,H.2]
  · have H := h i
    change (restrictedLower g T l b i:ℝ)≤rowFunctional (projected g T) i x ∧
      rowFunctional (projected g T) i x≤(restrictedLower g T l b i:ℝ)+1 at H
    simp only [restrictedLower,Int.cast_sub,Int.cast_mul] at H
    change (l i:ℝ)≤rowFunctional g i (realFacetLift T b x) ∧
      rowFunctional g i (realFacetLift T b x)≤(l i:ℝ)+1
    rw [hEval]
    constructor <;> linarith [H.1,H.2]

/-- An interior point is strict on every nonzero literal row (but zero rows may
be at a weak endpoint). This converse is needed after a geometric face restriction. -/
theorem realStripe_strict_of_interior {I : Type*} (g : I→Fin k→ℤ) (l : I→ℤ)
    (x : Fin k→ℝ) (hx : x∈interior (stripeSet g l)) : StrictStripe g l x := by
  classical
  refine ⟨interior_subset hx,?_⟩
  intro i hi
  have H : (l i:ℝ)≤rowFunctional g i x ∧ rowFunctional g i x≤(l i:ℝ)+1 :=
    (interior_subset hx : x∈stripeSet g l) i
  have hn : ∃ j, g i j≠0 := by
    by_contra! H'; exact hi (funext H')
  obtain ⟨j,hj⟩ := hn
  let u : Fin k→ℝ := Pi.single j 1
  have hu : rowFunctional g i u≠0 := by
    change (∑ c,(g i c:ℝ)*u c)≠0
    have H' : (∑ c,(g i c:ℝ)*u c)=(g i j:ℝ) := by simp [u,Pi.single_apply,mul_ite]
    rw [H']; exact_mod_cast hj
  let U : Set ℝ := {t | x+t • u∈interior (stripeSet g l)}
  have hU : IsOpen U := isOpen_interior.preimage (by fun_prop : Continuous (fun t:ℝ => x+t • u))
  have h0 : (0:ℝ)∈U := by simpa [U] using hx
  obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  let t := e/2
  have ht : 0<t := by dsimp [t]; positivity
  have htU : t∈U := hball (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.le]; dsimp [t]; linarith)
  have hntU : -t∈U := hball (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_neg,abs_of_nonneg ht.le]; dsimp [t]; linarith)
  have Ht : (l i:ℝ)≤rowFunctional g i (x+t • u) ∧ rowFunctional g i (x+t • u)≤(l i:ℝ)+1 :=
    (interior_subset htU : x+t • u∈stripeSet g l) i
  have Hnt : (l i:ℝ)≤rowFunctional g i (x+(-t) • u) ∧ rowFunctional g i (x+(-t) • u)≤(l i:ℝ)+1 :=
    (interior_subset hntU : x+(-t) • u∈stripeSet g l) i
  rw [map_add,map_smul,smul_eq_mul] at Ht Hnt
  constructor
  · by_contra! hbad
    have Hz : t*rowFunctional g i u=0 := by linarith [Ht.1,Hnt.1,H.1]
    exact hu ((mul_eq_zero.mp Hz).resolve_left ht.ne')
  · by_contra! hbad
    have Hz : t*rowFunctional g i u=0 := by linarith [Ht.2,Hnt.2,H.2]
    exact hu ((mul_eq_zero.mp Hz).resolve_left ht.ne')

/-- Real facet coordinate chart is onto the entire literal hyperplane, and all
its chart points lie on that hyperplane, by the genuine integral inverse. -/
theorem real_facet_chart {I : Type*} (g : I→Fin (k+1)→ℤ) (pivot : I)
    (T S : Matrix (Fin (k+1)) (Fin (k+1)) ℤ) (hTS : T*S=1)
    (hp : transformed g T pivot=Fin.cons 1 (fun _ => 0)) (b : ℤ) :
    (∀ x, rowFunctional g pivot (realFacetLift T b x)=(b:ℝ)) ∧
    ∀ v, rowFunctional g pivot v=(b:ℝ) → ∃ x, realFacetLift T b x=v := by
  have hTR : T.map (Int.castRingHom ℝ)*S.map (Int.castRingHom ℝ)=1 := by
    rw [← Matrix.map_mul,hTS]
    simp
  have hrow (z : Fin (k+1)→ℝ) : rowFunctional g pivot ((T.map (Int.castRingHom ℝ)) *ᵥ z)=z 0 := by
    change (fun j => (g pivot j:ℝ)) ⬝ᵥ (T.map (Int.castRingHom ℝ)) *ᵥ z = _
    rw [dotProduct_mulVec]
    have H : (fun j => (g pivot j:ℝ)) ᵥ* T.map (Int.castRingHom ℝ) =
        fun j => (transformed g T pivot j:ℝ) := by
      funext j; simp [transformed,vecMul,dotProduct,Matrix.map_apply]
    rw [H,hp]
    simp [dotProduct,Fin.sum_univ_succ]
  refine ⟨fun x => by simpa [realFacetLift] using hrow (Fin.cons (b:ℝ) x),?_⟩
  intro v hv
  let z := S.map (Int.castRingHom ℝ) *ᵥ v
  have hz : T.map (Int.castRingHom ℝ) *ᵥ z=v := by
    unfold z; rw [mulVec_mulVec,hTR,one_mulVec]
  have h0 : z 0=(b:ℝ) := by rw [← hrow z,hz,hv]
  exact ⟨Fin.tail z,by unfold realFacetLift; rw [← h0,Fin.cons_self_tail,hz]⟩

/-- A genuine relative open neighborhood on the primitive supporting
hyperplane gives a strict projected stripe point, retaining zero projected rows. -/
theorem relative_facet_projects_strict {I : Type*} (g : I→Fin (k+1)→ℤ) (l : I→ℤ)
    (pivot : I) (T S : Matrix (Fin (k+1)) (Fin (k+1)) ℤ) (hTS : T*S=1)
    (hp : transformed g T pivot=Fin.cons 1 (fun _ => 0)) (b : ℤ)
    (v : Fin (k+1)→ℝ) (hv : rowFunctional g pivot v=(b:ℝ))
    (O : Set (Fin (k+1)→ℝ)) (hO : IsOpen O) (hvO : v∈O)
    (hrel : ∀ y∈O, rowFunctional g pivot y=(b:ℝ)→RealStripe g l y) :
    ∃ x, StrictStripe (projected g T) (restrictedLower g T l b) x := by
  have H := real_facet_chart g pivot T S hTS hp b
  obtain ⟨x,hx⟩ := H.2 v hv
  let U := realFacetLift T b ⁻¹' O
  have hU : IsOpen U := hO.preimage (realFacetLift_continuous T b)
  have hxU : x∈U := by change realFacetLift T b x∈O; rwa [hx]
  have hsub : U⊆stripeSet (projected g T) (restrictedLower g T l b) := by
    intro y hy
    exact (real_facet_stripe_iff g l T b y).1 (hrel _ hy (H.1 y))
  exact ⟨x,realStripe_strict_of_interior _ _ x (interior_maximal hsub hU hxU)⟩

/-- A genuine primitive relative facet step supplies strict projected geometry,
full intrinsic row generation and the same determinant cap, plus an exact grid lift.
No coordinate completion, row lattice preservation or strictness is assumed. -/
theorem primitive_relative_facet_descent {I : Type*} [Fintype I]
    (g : I→Fin (k+1)→ℤ) (l : I→ℤ) (D : ℕ)
    (hspan : ∀ v : Fin (k+1)→ℤ, ∃ w : I→ℤ, ∀ j,(∑ i,w i*g i j)=v j)
    (hD : ∀ f : Fin (k+1)→I,(Matrix.of (fun i j => g (f i) j) :
      Matrix (Fin (k+1)) (Fin (k+1)) ℤ).det.natAbs≤D)
    (pivot : I) (hp : PrimitiveRow (g pivot)) (b : ℤ)
    (v : Fin (k+1)→ℝ) (hv : rowFunctional g pivot v=(b:ℝ))
    (O : Set (Fin (k+1)→ℝ)) (hO : IsOpen O) (hvO : v∈O)
    (hrel : ∀ y∈O, rowFunctional g pivot y=(b:ℝ)→RealStripe g l y) :
    ∃ T : Matrix (Fin (k+1)) (Fin (k+1)) ℤ,
      (∀ v : Fin k→ℤ, ∃ w : I→ℤ, ∀ j,(∑ i,w i*projected g T i j)=v j) ∧
      (∀ f : Fin k→I,(Matrix.of (fun i j => projected g T (f i) j) : Matrix (Fin k) (Fin k) ℤ).det.natAbs≤D) ∧
      (∃ x, StrictStripe (projected g T) (restrictedLower g T l b) x) ∧
      ∀ m q, StripeGrid (projected g T) (restrictedLower g T l b) m q →
        StripeGrid g l m (liftGrid T m b q) := by
  obtain ⟨T,S,hTS,hST,hp'⟩ := primitive_row_coordinate_completion (g pivot) hp
  exact ⟨T,projected_row_lattice_generation g T S hST hspan,
    projected_full_minor_bound g T S hTS pivot hp' D hD,
    relative_facet_projects_strict g l pivot T S hTS hp' b v hv O hO hvO hrel,
    fun m q => (stripe_grid_lift_iff g T l m b q).2⟩

/-- The zero-dimensional terminal chamber is an actual integral grid point at
all nonnegative scales, even when all the retained rows are constant. -/
theorem zero_dimension_stripe_grid {I : Type*} (g : I→Fin 0→ℤ) (l : I→ℤ)
    (v : Fin 0→ℝ) (hv : RealStripe g l v) (m : ℤ) (hm : 0≤m) :
    ∃ q : Fin 0→ℤ, StripeGrid g l m q := by
  refine ⟨fun i => Fin.elim0 i,?_⟩
  intro i
  have H := hv i
  simp at H
  have hL : l i≤0 := by exact_mod_cast H.1
  have hU : 0≤l i+1 := by exact_mod_cast H.2
  simp [dotProduct,mul_nonpos_of_nonneg_of_nonpos hm hL,mul_nonneg hm hU]

#print axioms primitive_row_bezout
#print axioms split_row_kernel_basis
#print axioms primitive_row_coordinate_completion
#print axioms primitive_row_grid_descent
#print axioms relative_facet_projects_strict
#print axioms primitive_relative_facet_descent
#print axioms zero_dimension_stripe_grid
end D5.S3.Combinatorics.Probability.CategoricalPrimitiveRowCompletion
