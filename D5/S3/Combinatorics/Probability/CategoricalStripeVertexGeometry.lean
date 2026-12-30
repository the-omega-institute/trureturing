/- GID: D5/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalStripeVertexGeometry
   mirror-E: none(waiver:stripe-vertex-geometry)
   anchors: []
   utility: none
   digest: Compact full-dimensional stripe chambers have an affine vertex simplex with full active integer panels. -/
import D5.S3.Combinatorics.Probability.CategoricalVertexDenominator
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Basis.VectorSpace

set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalStripeVertexGeometry
open scoped BigOperators
open Matrix Set
open D5.S3.Combinatorics.Probability.CategoricalVertexDenominator
open D5.S3.Combinatorics.Probability.CategoricalPrimitiveFacetDescent
open D5.S3.Combinatorics.Probability.FixedAlphabetMarkov

variable {I : Type*} {k : ℕ}

/-- Actual affine stripe carrier in the real parameter chart. -/
def stripeSet (g : I→Fin k→ℤ) (l : I→ℤ) : Set (Fin k→ℝ) :=
  {v | RealStripe g l v}

/-- Each literal integer row viewed as a real linear functional. -/
def rowFunctional (g : I→Fin k→ℤ) (i : I) : (Fin k→ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ j,(g i j : ℝ)*v j
  map_add' x y := by simp [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

private theorem rowFunctional_continuous (g : I→Fin k→ℤ) (i : I) :
    Continuous (rowFunctional g i) := (rowFunctional g i).continuous_of_finiteDimensional

/-- A feasible chamber point strict on every nonconstant row. Zero projected
rows retain their weak integral inequalities and need not be strictly feasible. -/
def StrictStripe (g : I→Fin k→ℤ) (l : I→ℤ) (v : Fin k→ℝ) : Prop :=
  RealStripe g l v ∧ ∀ i, g i≠0 →
    (l i : ℝ)<rowFunctional g i v ∧ rowFunctional g i v<(l i : ℝ)+1

/-- The nonconstant strict stripe locus is open. A feasible constant row is
unrestricted throughout the ambient affine chart, even at equality. -/
theorem stripe_interior_nonempty [Fintype I] (g : I→Fin k→ℤ) (l : I→ℤ)
    (v : Fin k→ℝ) (hv : StrictStripe g l v) :
    (interior (stripeSet g l)).Nonempty := by
  classical
  let U : Set (Fin k→ℝ) := ⋂ i, if g i=0 then univ else
    {x | (l i : ℝ)<rowFunctional g i x ∧ rowFunctional g i x<(l i : ℝ)+1}
  have hOpen : IsOpen U := isOpen_iInter_of_finite fun i => by
    by_cases hi : g i=0
    · simp [hi]
    · rw [ite_eq_right hi]
      exact (isOpen_lt continuous_const (rowFunctional_continuous g i)).inter
        (isOpen_lt (rowFunctional_continuous g i) continuous_const)
  have hsub : U⊆stripeSet g l := by
    intro x hx i
    by_cases hi : g i=0
    · have H := hv.1 i
      change (l i:ℝ)≤∑ j,(g i j:ℝ)*x j ∧ ∑ j,(g i j:ℝ)*x j≤(l i:ℝ)+1
      simp [hi] at H ⊢
      exact H
    · have H := mem_iInter.mp hx i
      rw [ite_eq_right hi] at H
      exact ⟨H.1.le,H.2.le⟩
  have hvU : v∈U := by
    apply mem_iInter.mpr
    intro i
    by_cases hi : g i=0
    · simp [hi]
    · rw [ite_eq_right hi]
      exact hv.2 i hi
  exact ⟨v,interior_maximal hsub hOpen hvU⟩

/-- Nonvacuity regression: the retained zero row has lower-endpoint equality,
while the other row is strictly feasible. -/
theorem retained_zero_row_strict_witness :
    StrictStripe (fun i : Fin 2 => fun _j : Fin 1 => if i=0 then (0:ℤ) else 1)
      (fun _ => 0) (fun _ => (1:ℝ)/2) := by
  constructor
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_one]
  · intro i hi
    fin_cases i
    · exact False.elim (hi (by funext j; simp))
    · norm_num [rowFunctional,Fin.sum_univ_one]

theorem stripeSet_isClosed (g : I→Fin k→ℤ) (l : I→ℤ) :
    IsClosed (stripeSet g l) := by
  have heq : stripeSet g l = ⋂ i,{x | (l i : ℝ)≤rowFunctional g i x ∧
      rowFunctional g i x≤(l i : ℝ)+1} := by
    ext x
    change (∀ i, (l i:ℝ)≤rowFunctional g i x ∧ rowFunctional g i x≤(l i:ℝ)+1) ↔ _
    simp only [mem_iInter,Set.mem_ofPred_eq]
  rw [heq]
  exact isClosed_iInter fun i =>
    (isClosed_le continuous_const (rowFunctional_continuous g i)).inter
      (isClosed_le (rowFunctional_continuous g i) continuous_const)

theorem stripeSet_convex (g : I→Fin k→ℤ) (l : I→ℤ) :
    Convex ℝ (stripeSet g l) := by
  intro x hx y hy a b ha hb hab i
  have Hx := hx i
  have Hy := hy i
  change (l i : ℝ)≤rowFunctional g i x ∧ rowFunctional g i x≤(l i : ℝ)+1 at Hx
  change (l i : ℝ)≤rowFunctional g i y ∧ rowFunctional g i y≤(l i : ℝ)+1 at Hy
  change (l i : ℝ)≤rowFunctional g i (a • x+b • y) ∧
    rowFunctional g i (a • x+b • y)≤(l i : ℝ)+1
  rw [map_add,map_smul,map_smul]
  simp only [smul_eq_mul]
  constructor
  · calc
      (l i:ℝ) = (a+b)*(l i:ℝ) := by rw [hab,one_mul]
      _ = a*(l i:ℝ)+b*(l i:ℝ) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left Hx.1 ha) (mul_le_mul_of_nonneg_left Hy.1 hb)
  · calc
      _ ≤ a*((l i:ℝ)+1)+b*((l i:ℝ)+1) :=
        add_le_add (mul_le_mul_of_nonneg_left Hx.2 ha) (mul_le_mul_of_nonneg_left Hy.2 hb)
      _ = (a+b)*((l i:ℝ)+1) := by ring
      _ = _ := by rw [hab,one_mul]

/-- A literal active stripe row reaches an integral endpoint. -/
def ActiveAt (g : I→Fin k→ℤ) (l : I→ℤ) (v : Fin k→ℝ) (i : I) : Prop :=
  rowFunctional g i v=(l i : ℝ) ∨ rowFunctional g i v=(l i : ℝ)+1

/-- At an extreme point no nonzero direction can annihilate all active normals.
A small symmetric displacement is inside every slack row by finite openness. -/
theorem extreme_no_active_annihilator [Fintype I] (g : I→Fin k→ℤ) (l : I→ℤ)
    (v : Fin k→ℝ) (he : v∈(stripeSet g l).extremePoints ℝ)
    (w : Fin k→ℝ) (hw : ∀ i, ActiveAt g l v i → rowFunctional g i w=0) :
    w=0 := by
  classical
  let O : Set ℝ := ⋂ i, if ActiveAt g l v i then univ else
    {t | (l i : ℝ)<rowFunctional g i v+t*rowFunctional g i w ∧
      rowFunctional g i v+t*rowFunctional g i w<(l i : ℝ)+1}
  have hO : IsOpen O := isOpen_iInter_of_finite fun i => by
    by_cases hi : ActiveAt g l v i
    · simp [hi]
    · rw [ite_eq_right hi]
      have H : Continuous (fun s : ℝ => rowFunctional g i v+s*rowFunctional g i w) := by fun_prop
      exact (isOpen_lt continuous_const H).inter (isOpen_lt H continuous_const)
  have h0 : (0:ℝ)∈O := by
    apply mem_iInter.mpr
    intro i
    by_cases hi : ActiveAt g l v i
    · simp [hi]
    · rw [ite_eq_right hi]
      have H := he.1 i
      change (l i : ℝ)≤rowFunctional g i v ∧ rowFunctional g i v≤(l i : ℝ)+1 at H
      unfold ActiveAt at hi
      simp only [not_or] at hi
      simp only [Set.mem_ofPred_eq,zero_mul,add_zero]
      exact ⟨lt_of_le_of_ne H.1 (Ne.symm hi.1),lt_of_le_of_ne H.2 hi.2⟩
  obtain ⟨e,hepos,hball⟩ := Metric.isOpen_iff.mp hO 0 h0
  let t := e/2
  have ht : 0<t := by dsimp [t]; positivity
  have htin : t∈O := hball (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.le]
    dsimp [t]; linarith)
  have hntin : -t∈O := hball (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_neg,abs_of_nonneg ht.le]
    dsimp [t]; linarith)
  have hmove (s : ℝ) (hs : s∈O) : v+s • w∈stripeSet g l := by
    intro i
    change (l i : ℝ)≤rowFunctional g i (v+s • w) ∧ rowFunctional g i (v+s • w)≤(l i : ℝ)+1
    rw [map_add,map_smul,smul_eq_mul]
    by_cases hi : ActiveAt g l v i
    · rw [hw i hi,mul_zero,add_zero]
      exact he.1 i
    · have H := mem_iInter.mp hs i
      rw [ite_eq_right hi] at H
      exact ⟨H.1.le,H.2.le⟩
  have hmid : v∈openSegment ℝ (v+t • w) (v+(-t) • w) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    funext i
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  have H := he.2 (hmove t htin) (hmove (-t) hntin) hmid
  funext i
  have Hi := congrFun H i
  change v i+t*w i=v i at Hi
  exact (mul_eq_zero.mp (show t*w i=0 by linarith)).resolve_left ht.ne'

/-- Every real linear functional is evaluation against its coefficient vector
on the standard finite coordinate space. -/
private theorem linearFunctional_sum (F : (Fin k→ℝ) →ₗ[ℝ] ℝ) (x : Fin k→ℝ) :
    F x=∑ j,x j*F (Pi.single j (1:ℝ)) := by
  have hx : (∑ j,x j • Pi.single j (1:ℝ))=x := by
    funext i
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,mul_ite]
  calc
    F x = F (∑ j,x j • Pi.single j (1:ℝ)) := congrArg F hx.symm
    _ = _ := by simp [map_sum,map_smul,smul_eq_mul]

/-- The actual active literal normals span the full real coordinate space at
every extreme stripe point. -/
theorem extreme_active_normals_span [Fintype I] (g : I→Fin k→ℤ) (l : I→ℤ)
    (v : Fin k→ℝ) (he : v∈(stripeSet g l).extremePoints ℝ) :
    Submodule.span ℝ {x : Fin k→ℝ | ∃ i, ActiveAt g l v i ∧ x=(fun j => (g i j:ℝ))}=⊤ := by
  classical
  let S : Set (Fin k→ℝ) := {x | ∃ i, ActiveAt g l v i ∧ x=(fun j => (g i j:ℝ))}
  change Submodule.span ℝ S=⊤
  by_contra hn
  obtain ⟨F,hF,hker⟩ := (Submodule.span ℝ S).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hn)
  let w : Fin k→ℝ := fun j => F (Pi.single j (1:ℝ))
  have hw : ∀ i, ActiveAt g l v i → rowFunctional g i w=0 := by
    intro i hi
    have H : (fun j => (g i j:ℝ))∈LinearMap.ker F := hker (Submodule.subset_span ⟨i,hi,rfl⟩)
    change F (fun j => (g i j:ℝ))=0 at H
    simpa [linearFunctional_sum F (fun j => (g i j:ℝ)), rowFunctional,w] using H
  have hW := extreme_no_active_annihilator g l v he w hw
  apply hF
  apply LinearMap.ext
  intro x
  change F x=0
  rw [linearFunctional_sum F]
  change ∑ j,x j*w j=0
  rw [hW]
  simp

/-- Each extreme point admits a full independent selection of literal active
rows, all with integer endpoint right-hand sides. -/
theorem extreme_full_active_panel [Fintype I] (g : I→Fin k→ℤ) (l : I→ℤ)
    (v : Fin k→ℝ) (he : v∈(stripeSet g l).extremePoints ℝ) :
    ∃ f : Fin k→I, ∃ b : Fin k→ℤ,
      (Matrix.of (fun i j => g (f i) j) : Matrix (Fin k) (Fin k) ℤ).det≠0 ∧
      ∀ i, ∑ j,(g (f i) j : ℝ)*v j=(b i : ℝ) := by
  classical
  let S : Set (Fin k→ℝ) := {x | ∃ i, ActiveAt g l v i ∧ x=(fun j => (g i j:ℝ))}
  have hspan : Submodule.span ℝ S=⊤ := extreme_active_normals_span g l v he
  have hdim : Module.finrank ℝ (Submodule.span ℝ S)=k := by
    rw [hspan,finrank_top,Module.finrank_fin_fun]
  obtain ⟨p,hp,_,hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  let e : Fin k→Fin (Module.finrank ℝ (Submodule.span ℝ S)) := Fin.cast hdim.symm
  have H := fun j => hp (e j)
  change ∀ j, ∃ i, ActiveAt g l v i ∧ p (e j)=(fun a => (g i a : ℝ)) at H
  choose f hf hEq using H
  have hli' : LinearIndependent ℝ (fun j : Fin k => (fun a : Fin k => (g (f j) a:ℝ))) := by
    have H' := hli.comp e (Fin.cast_injective hdim.symm)
    convert H' using 1
    funext j
    exact (hEq j).symm
  let A : Matrix (Fin k) (Fin k) ℤ := Matrix.of (fun i j => g (f i) j)
  let B := A.map (Int.castRingHom ℝ)
  have hB : IsUnit B := Matrix.linearIndependent_row_iff_isUnit.mp hli'
  have hBdet : B.det≠0 := ((Matrix.isUnit_iff_isUnit_det B).mp hB).ne_zero
  have hAdet : A.det≠0 := by
    have HH := (Int.castRingHom ℝ).map_det A
    change (A.det:ℝ)=B.det at HH
    exact_mod_cast (HH ▸ hBdet)
  let b : Fin k→ℤ := fun i => if rowFunctional g (f i) v=(l (f i):ℝ)
    then l (f i) else l (f i)+1
  refine ⟨f,b,hAdet,?_⟩
  intro i
  change rowFunctional g (f i) v=(b i:ℝ)
  rcases hf i with hL | hU
  · simp [b,hL]
  · by_cases hL : rowFunctional g (f i) v=(l (f i):ℝ)
    · simp [b,hL]
    · simp [b,hL,hU]

/-- Intrinsic integer row-lattice generation implies real row-span fullness. -/
theorem intrinsic_rows_real_span [Fintype I] (g : I→Fin k→ℤ)
    (hspan : ∀ v : Fin k→ℤ, ∃ w : I→ℤ, ∀ j, (∑ i,w i*g i j)=v j) :
    Submodule.span ℝ (Set.range (fun i j => (g i j:ℝ)))=⊤ := by
  classical
  let S : Set (Fin k→ℝ) := Set.range (fun i j => (g i j:ℝ))
  change Submodule.span ℝ S=⊤
  have hUnit : ∀ j : Fin k, Pi.single j (1:ℝ)∈Submodule.span ℝ S := by
    intro j
    obtain ⟨w,hw⟩ := hspan (Pi.single j (1:ℤ))
    have H : (∑ i,(w i:ℝ) • (fun c => (g i c:ℝ)))=Pi.single j (1:ℝ) := by
      funext c
      have hc := hw c
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      by_cases h : c=j
      · subst c; simp only [Pi.single_eq_same] at hc ⊢; exact_mod_cast hc
      · have h' : j≠c := Ne.symm h
        simp [Pi.single_apply,h,h'] at hc ⊢
        exact_mod_cast hc
    rw [← H]
    exact (Submodule.span ℝ S).sum_mem fun i _ =>
      (Submodule.span ℝ S).smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  apply top_unique
  intro x _
  have H : (∑ j,x j • Pi.single j (1:ℝ))=x := by
    funext c; simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,mul_ite]
  rw [← H]
  exact (Submodule.span ℝ S).sum_mem fun j _ => (Submodule.span ℝ S).smul_mem _ (hUnit j)

/-- Extract an actual square full minor from intrinsic integral row generation. -/
theorem intrinsic_rows_full_minor [Fintype I] (g : I→Fin k→ℤ)
    (hspan : ∀ v : Fin k→ℤ, ∃ w : I→ℤ, ∀ j, (∑ i,w i*g i j)=v j) :
    ∃ f : Fin k→I,(Matrix.of (fun i j => g (f i) j) : Matrix (Fin k) (Fin k) ℤ).det≠0 := by
  classical
  let S : Set (Fin k→ℝ) := Set.range (fun i j => (g i j:ℝ))
  have hS : Submodule.span ℝ S=⊤ := intrinsic_rows_real_span g hspan
  have hdim : Module.finrank ℝ (Submodule.span ℝ S)=k := by
    rw [hS,finrank_top,Module.finrank_fin_fun]
  obtain ⟨p,hp,_,hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  let e : Fin k→Fin (Module.finrank ℝ (Submodule.span ℝ S)) := Fin.cast hdim.symm
  have H := fun j => hp (e j)
  change ∀ j, ∃ i, (fun a => (g i a:ℝ))=p (e j) at H
  choose f hf using H
  have hli' : LinearIndependent ℝ (fun j : Fin k => (fun a : Fin k => (g (f j) a:ℝ))) := by
    have H' := hli.comp e (Fin.cast_injective hdim.symm)
    convert H' using 1
    funext j
    exact hf j
  let A : Matrix (Fin k) (Fin k) ℤ := Matrix.of (fun i j => g (f i) j)
  let B := A.map (Int.castRingHom ℝ)
  have hB : IsUnit B := Matrix.linearIndependent_row_iff_isUnit.mp hli'
  have hBdet : B.det≠0 := ((Matrix.isUnit_iff_isUnit_det B).mp hB).ne_zero
  have HH := (Int.castRingHom ℝ).map_det A
  change (A.det:ℝ)=B.det at HH
  exact ⟨f, by exact_mod_cast (HH ▸ hBdet)⟩

/-- A full independent row panel bounds the stripe chamber: its image under
that panel lies in the compact product of literal endpoint intervals, and the
continuous inverse maps this box back to a compact superset. -/
theorem stripeSet_compact_of_full_minor (g : I→Fin k→ℤ) (l : I→ℤ)
    (f : Fin k→I)
    (hdet : (Matrix.of (fun i j => g (f i) j) : Matrix (Fin k) (Fin k) ℤ).det≠0) :
    IsCompact (stripeSet g l) := by
  let A : Matrix (Fin k) (Fin k) ℤ := Matrix.of (fun i j => g (f i) j)
  let B := A.map (Int.castRingHom ℝ)
  have hB : IsUnit B.det := by
    have H := (Int.castRingHom ℝ).map_det A
    change (A.det:ℝ)=B.det at H
    rw [← H]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hdet)
  let Box : Set (Fin k→ℝ) := Set.univ.pi (fun i => Set.Icc (l (f i):ℝ) ((l (f i):ℝ)+1))
  have hc : IsCompact Box := isCompact_univ_pi fun i => isCompact_Icc
  let F : (Fin k→ℝ) →ₗ[ℝ] (Fin k→ℝ) := (B⁻¹).mulVecLin
  have hCont : Continuous F := F.continuous_of_finiteDimensional
  have hsub : stripeSet g l⊆F '' Box := by
    intro x hx
    refine ⟨B *ᵥ x,?_,?_⟩
    · intro i _
      exact hx (f i)
    · change B⁻¹ *ᵥ (B *ᵥ x)=x
      rw [mulVec_mulVec,nonsing_inv_mul B hB,one_mulVec]
  exact (hc.image hCont).of_isClosed_subset (stripeSet_isClosed g l) hsub

/-- The old compactness assumption is discharged by the actual intrinsic row
lattice generation preserved under primitive descent. -/
theorem stripeSet_compact_of_intrinsic_rows [Fintype I] (g : I→Fin k→ℤ) (l : I→ℤ)
    (hspan : ∀ v : Fin k→ℤ, ∃ w : I→ℤ, ∀ j, (∑ i,w i*g i j)=v j) :
    IsCompact (stripeSet g l) := by
  obtain ⟨f,hf⟩ := intrinsic_rows_full_minor g hspan
  exact stripeSet_compact_of_full_minor g l f hf

/-- A compact full-dimensional stripe carrier contains an affinely independent
simplex of extreme points, using the actual finite-dimensional Krein-Milman theorem
and closedness of finite-dimensional affine subspaces. -/
theorem stripe_extreme_vertex_simplex (g : I→Fin k→ℤ) (l : I→ℤ)
    (hc : IsCompact (stripeSet g l)) (hi : (interior (stripeSet g l)).Nonempty) :
    ∃ v : Fin (k+1)→Fin k→ℝ, AffineIndependent ℝ v ∧
      ∀ a, v a∈(stripeSet g l).extremePoints ℝ := by
  classical
  let P := stripeSet g l
  let E := P.extremePoints ℝ
  have hSpanP : affineSpan ℝ P=⊤ :=
    ((stripeSet_convex g l).interior_nonempty_iff_affineSpan_eq_top).mp hi
  have hsub : P⊆(affineSpan ℝ E : Set (Fin k→ℝ)) := by
    have H := closure_convexHull_extremePoints hc (stripeSet_convex g l)
    change closure (convexHull ℝ E)=P at H
    rw [← H]
    exact closure_minimal (convexHull_subset_affineSpan E)
      (AffineSubspace.closed_of_finiteDimensional (affineSpan ℝ E))
  have hSpanE : affineSpan ℝ E=⊤ := top_unique <| hSpanP ▸
    (affineSpan_le.mpr hsub)
  obtain ⟨s,hs,b,hb⟩ := AffineBasis.exists_affine_subbasis hSpanE
  letI := b.setFinite.fintype
  have hcard : Fintype.card s=k+1 := by rw [b.card_eq_finrank_add_one,Module.finrank_fin_fun]
  let e : Fin (k+1) ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  let v : Fin (k+1)→Fin k→ℝ := fun i => (e i : Fin k→ℝ)
  refine ⟨v,?_ ,fun a => hs (e a).2⟩
  have H := b.ind.comp_embedding e.toEmbedding
  rw [hb] at H
  exact H

/-- Existence of the active integer vertex simplex used by the denominator theorem.
The compactness and strict stripe point hypotheses are the actual geometric data. -/
theorem stripe_active_vertex_simplex [Fintype I] (g : I→Fin k→ℤ) (l : I→ℤ)
    (hc : IsCompact (stripeSet g l))
    (x : Fin k→ℝ)
    (hx : StrictStripe g l x) :
    ∃ v : Fin (k+1)→Fin k→ℝ, AffineIndependent ℝ v ∧ (∀ a, RealStripe g l (v a)) ∧
      ∃ f : Fin (k+1)→Fin k→I, ∃ b : Fin (k+1)→Fin k→ℤ,
      (∀ a,(Matrix.of (fun i j => g (f a i) j) : Matrix (Fin k) (Fin k) ℤ).det≠0) ∧
      ∀ a i, ∑ j,(g (f a i) j : ℝ)*v a j=(b a i : ℝ) := by
  classical
  obtain ⟨v,hv,he⟩ := stripe_extreme_vertex_simplex g l hc (stripe_interior_nonempty g l x hx)
  have H := fun a => extreme_full_active_panel g l (v a) (he a)
  choose f b hdet hsol using H
  exact ⟨v,hv,fun a => (he a).1,f,b,hdet,hsol⟩

/-- Complete large-determinant terminal-stripe theorem: the actual intrinsic
row generation, literal full-minor bound and strict stripe witness imply grid
feasibility at the sharp scale whenever the terminal dimension inequality holds.
No compactness, vertex choice, denominator, gcd, or coin threshold is assumed. -/
theorem large_determinant_terminal_stripe [Fintype I]
    (g : I→Fin k→ℤ) (l : I→ℤ) (D : ℕ)
    (hspan : ∀ v : Fin k→ℤ, ∃ w : I→ℤ, ∀ j,(∑ i,w i*g i j)=v j)
    (hD : ∀ f : Fin k→I,(Matrix.of (fun i j => g (f i) j) :
      Matrix (Fin k) (Fin k) ℤ).det.natAbs≤D)
    (x : Fin k→ℝ)
    (hx : StrictStripe g l x)
    (j₀ m : ℤ) (hj : 2≤j₀) (hdim : (k:ℤ)≤j₀)
    (hDelta : 2*j₀+2≤(D:ℤ)) (hm : ((D:ℤ)-1)*((D:ℤ)-2)≤m) :
    ∃ q : Fin k→ℤ, StripeGrid g l m q := by
  obtain ⟨v,hv,hstripe,f,b,hdet,hsol⟩ := stripe_active_vertex_simplex g l
    (stripeSet_compact_of_intrinsic_rows g l hspan) x hx
  exact large_determinant_grid_from_active_vertices g l D hD v hstripe f b hdet hsol
    (augmented_det_of_affineIndependent v hv) j₀ m hj hdim hDelta hm

/-- Actual capped categorical table after the last primitive facet descent:
only the terminal projected row-lattice/minor certificates, strict stripe witness,
terminal dimension, and actual marginal/box chart are required. -/
theorem actual_capped_marginal_terminal_stripe_lift [Fintype I] {C : Type*}
    {A : C→Type*} [∀ c, DecidableEq (A c)] (lab : ∀ c, I→A c)
    (g : I→Fin (k+1)→ℤ) (T : Matrix (Fin (k+1)) (Fin (k+1)) ℤ)
    (z₀ l U : I→ℤ) (m B : ℤ) (hm : 0≤m)
    (hlo : ∀ i, 0≤z₀ i+l i) (hhi : ∀ i, z₀ i+l i+1≤U i)
    (hker : ∀ c a v, marginal (lab c) (fun i => g i a) v=0)
    (D : ℕ)
    (hspan : ∀ v : Fin k→ℤ, ∃ w : I→ℤ, ∀ j,(∑ i,w i*projected g T i j)=v j)
    (hD : ∀ f : Fin k→I,(Matrix.of (fun i j => projected g T (f i) j) :
      Matrix (Fin k) (Fin k) ℤ).det.natAbs≤D)
    (x : Fin k→ℝ)
    (hx : StrictStripe (projected g T) (restrictedLower g T l B) x)
    (j₀ : ℤ) (hj : 2≤j₀) (hdim : (k:ℤ)≤j₀) (hDelta : 2*j₀+2≤(D:ℤ))
    (hsharp : ((D:ℤ)-1)*((D:ℤ)-2)≤m) :
    ∃ z : I→ℤ, (∀ i, 0≤z i ∧ z i≤m*U i) ∧
      ∀ c v, marginal (lab c) z v=m*marginal (lab c) z₀ v := by
  obtain ⟨q,hq⟩ := large_determinant_terminal_stripe (projected g T)
    (restrictedLower g T l B) D hspan hD x hx j₀ m hj hdim hDelta hsharp
  exact actual_capped_marginal_facet_lift lab g T z₀ l U m B hm hlo hhi hker q hq

#print axioms extreme_no_active_annihilator
#print axioms extreme_active_normals_span
#print axioms extreme_full_active_panel
#print axioms stripe_extreme_vertex_simplex
#print axioms stripe_active_vertex_simplex
#print axioms stripeSet_compact_of_intrinsic_rows
#print axioms large_determinant_terminal_stripe
#print axioms actual_capped_marginal_terminal_stripe_lift
end D5.S3.Combinatorics.Probability.CategoricalStripeVertexGeometry
