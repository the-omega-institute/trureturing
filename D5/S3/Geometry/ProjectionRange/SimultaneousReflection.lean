/- GID: D5/S3/Geometry/ProjectionRange/SimultaneousReflection
   generality: G
   mirror-B: D5/B/S3/Geometry/ProjectionRange/SimultaneousReflection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Difference and sum subspaces classify normals simultaneously reflecting arbitrary pairs of vectors. -/
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.Abel

noncomputable section
namespace D5.S3.Geometry.ProjectionRange.SimultaneousReflection
open Submodule
open scoped InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {ι : Type*}

/-- Action on an indexed family by the reflection with normal line spanned by `n`. -/
def reflected (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 E] (n : E) (x : ι → E) : ι → E :=
  fun i => (𝕜 ∙ n)ᗮ.reflection (x i)

/-- Linear span of all prescribed displacements. -/
def displacements (𝕜 : Type*) [RCLike 𝕜] [Module 𝕜 E] (x y : ι → E) : Submodule 𝕜 E :=
  span 𝕜 (Set.range fun i => x i-y i)

/-- Common perpendiculars to all pair sums, including stationary pairs. -/
def admissible (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 E] (x y : ι → E) : Submodule 𝕜 E :=
  (span 𝕜 (Set.range fun i => x i+y i))ᗮ

private theorem pair_iff (n a b : E) :
    (𝕜 ∙ n)ᗮ.reflection a=b ↔ a-b ∈ 𝕜 ∙ n ∧ a+b ∈ (𝕜 ∙ n)ᗮ := by
  let K := (𝕜 ∙ n)
  change Kᗮ.reflection a=b ↔ a-b ∈ K ∧ a+b ∈ Kᗮ
  constructor
  · intro h
    have back : Kᗮ.reflection b=a := by rw [←h]; simp
    have flip : Kᗮ.reflection (a-b)=-(a-b) := by rw [map_sub,h,back]; abel
    have fix : Kᗮ.reflection (a+b)=a+b := by rw [map_add,h,back,add_comm]
    refine ⟨(K.reflection_eq_self_iff _).mp ?_,(Kᗮ.reflection_eq_self_iff _).mp fix⟩
    rw [reflection_orthogonal_apply] at flip
    exact neg_inj.mp flip
  · rintro ⟨d,s⟩
    have flip := K.reflection_mem_subspace_orthogonal_precomplement_eq_neg d
    have fix := Kᗮ.reflection_mem_subspace_eq_self s
    apply smul_right_injective E (two_ne_zero : (2:𝕜) ≠ 0)
    simp only [two_smul]
    convert! congr($fix + $flip) using 1
    · simp
    · abel

private theorem normal_iff (n : E) (x y : ι → E) :
    reflected 𝕜 n x = y ↔ displacements 𝕜 x y ≤ 𝕜 ∙ n ∧ 𝕜 ∙ n ≤ admissible 𝕜 x y := by
  have sums : 𝕜 ∙ n ≤ admissible 𝕜 x y ↔ ∀ i, x i+y i ∈ (𝕜 ∙ n)ᗮ := by
    rw [admissible,←isOrtho_iff_le,isOrtho_comm,isOrtho_iff_le,span_le]
    exact Set.range_subset_iff
  rw [sums,displacements,span_le,Set.range_subset_iff,funext_iff]
  exact ⟨fun h => ⟨fun i => ((pair_iff n _ _).mp (h i)).1,fun i => ((pair_iff n _ _).mp (h i)).2⟩,
    fun ⟨hd,hs⟩ i => (pair_iff n _ _).mpr ⟨hd i,hs i⟩⟩

private theorem line_eq {a n : E} (ha : a ≠ 0) (h : a ∈ 𝕜 ∙ n) : (𝕜 ∙ a) = 𝕜 ∙ n := by
  rcases mem_span_singleton.mp h with ⟨c,rfl⟩
  have hc : c ≠ 0 := by rintro rfl; simp at ha
  exact span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc) _

/-- All common Householder reflections are classified by the displacement span and the
common perpendiculars to the pair sums. A nonstationary pair determines the normal
line; for stationary data every common perpendicular works. -/
theorem simultaneous_reflection (n : E) (x y : ι → E) :
    (reflected 𝕜 n x=y ↔ displacements 𝕜 x y ≤ 𝕜 ∙ n ∧ 𝕜 ∙ n ≤ admissible 𝕜 x y) ∧
    ((∃ m : E, reflected 𝕜 m x=y) ↔
      (∃ m : E, displacements 𝕜 x y ≤ 𝕜 ∙ m) ∧ displacements 𝕜 x y ≤ admissible 𝕜 x y) ∧
    (∀ j, x j ≠ y j → (∃ m : E, reflected 𝕜 m x=y) →
      reflected 𝕜 (x j-y j) x=y ∧
        (∀ m : E, reflected 𝕜 m x=y ↔ (𝕜 ∙ m) = 𝕜 ∙ (x j-y j))) ∧
    (x=y → (reflected 𝕜 n x=y ↔ n ∈ admissible 𝕜 x y)) := by
  have mem (i : ι) : x i-y i ∈ displacements 𝕜 x y := subset_span ⟨i,rfl⟩
  have zero (h : x=y) : displacements 𝕜 x y=⊥ := by
    subst y
    apply eq_bot_iff.mpr
    rw [displacements,span_le,Set.range_subset_iff]
    simp
  refine ⟨normal_iff n x y,⟨?_,?_⟩,?_,?_⟩
  · rintro ⟨m,hm⟩
    obtain ⟨lo,hi⟩ := (normal_iff m x y).mp hm
    exact ⟨⟨m,lo⟩,lo.trans hi⟩
  · rintro ⟨⟨m,hm⟩,inside⟩
    by_cases eq : x=y
    · refine ⟨0,(normal_iff 0 x y).mpr ?_⟩
      simp [zero eq,span_zero_singleton]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp eq
      have id := line_eq (sub_ne_zero.mpr hi) (hm (mem i))
      refine ⟨x i-y i,(normal_iff _ x y).mpr ⟨id.symm ▸ hm,?_⟩⟩
      exact (span_singleton_le_iff_mem ..).mpr (inside (mem i))
  · rintro j hj ⟨m,hm⟩
    obtain ⟨lo,hi⟩ := (normal_iff m x y).mp hm
    have eq := line_eq (sub_ne_zero.mpr hj) (lo (mem j))
    have fit := (normal_iff (x j-y j) x y).mpr (eq.symm ▸ And.intro lo hi)
    refine ⟨fit,fun k => ⟨fun h => (line_eq (sub_ne_zero.mpr hj) (((normal_iff k x y).mp h).1 (mem j))).symm,?_⟩⟩
    intro id
    rw [normal_iff,id]
    exact (normal_iff _ x y).mp fit
  · intro h
    rw [normal_iff,zero h,span_singleton_le_iff_mem]
    simp

end D5.S3.Geometry.ProjectionRange.SimultaneousReflection
