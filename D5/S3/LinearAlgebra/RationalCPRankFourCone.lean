/- GID: D5/S3/LinearAlgebra/RationalCPRankFourCone
   generality: I
   mirror-B: D5/B/S3/LinearAlgebra/RationalCPRankFourCone
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact cone membership from the literal 32 facet rows and three adjacent facet readers. -/
import D5.S3.LinearAlgebra.RationalCPRankFourData
import Mathlib.Data.Fintype.Lattice

noncomputable section
open Matrix
open scoped Matrix BigOperators
set_option autoImplicit false
namespace D5.S3.LinearAlgebra.RationalCPRankFourCone
open D5.S3.LinearAlgebra.RationalCPRankFourData
def rDot (f : Fin 32) (x : Vec) : ℝ := ∑ i, (facetQ f i:ℝ)*x i
def originR : Vec := fun i => originQ i
def Cone (x : Vec) : Prop := ∀ f, 0≤rDot f x

theorem rDot_cast (f : Fin 32) (x : QVec) : rDot f (fun i => (x i:ℝ)) = (rowDotQ f x:ℝ) := by
  simp [rDot,rowDotQ,Rat.cast_sum,Rat.cast_mul]
theorem origin_posR (f : Fin 32) : 0 < rDot f originR := by
  change 0 < rDot f (fun i => (originQ i:ℝ))
  rw [rDot_cast]
  exact_mod_cast origin_strict f
theorem ray_in_cone (v : Vtx) : Cone (rayR v) := by
  intro f
  change 0 ≤ rDot f (fun i => (genQ v i:ℝ))
  rw [rDot_cast]
  exact_mod_cast ray_nonnegative_read f v
theorem origin_sum (i : F4) : originR i = ∑ v : Vtx, rayR v i := by
  simp [originR,originQ,rayR,Rat.cast_sum]
theorem rDot_sub_smul (f : Fin 32) (x y : Vec) (s : ℝ) :
    rDot f (fun k => x k-s*y k) = rDot f x-s*rDot f y := by
  simp only [rDot,mul_sub,Finset.sum_sub_distrib]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem facet_reader_identity (f : Fin 32) (i j : F4) :
    (∑ e : Fin 3, rayR (faceVertex f e) i * (facetQ (adjFacet f e) j:ℝ) / (diagRead f e:ℝ)) +
      (facetComplement f i:ℝ)*(facetQ f j:ℝ) = if i=j then 1 else 0 := by
  have h := congrArg (fun z : ℚ => (z:ℝ)) (facet_coordinate_identity f i j)
  push_cast at h
  by_cases hij : i=j <;> simp [hij,rayR] at h ⊢ <;> exact h

theorem facet_decompose (x : Vec) (f : Fin 32) (hx : Cone x) (hz : rDot f x=0) :
    ∃ a : Fin 3 → ℝ, (∀ e, 0≤a e) ∧ ∀ i, x i=∑ e, a e*rayR (faceVertex f e) i := by
  let a : Fin 3 → ℝ := fun e => rDot (adjFacet f e) x / (diagRead f e:ℝ)
  have ha (e : Fin 3) : 0≤a e := by
    have hd : 0<(diagRead f e:ℝ) := by exact_mod_cast facet_positive_read f e
    exact div_nonneg (hx (adjFacet f e)) hd.le
  refine ⟨a,ha,fun i => ?_⟩
  have hsum :
      (∑ e : Fin 3, a e*rayR (faceVertex f e) i)+(facetComplement f i:ℝ)*rDot f x=x i := by
    calc
      _ = (∑ e : Fin 3, ∑ j : F4,
          (rayR (faceVertex f e) i*(facetQ (adjFacet f e) j:ℝ)/(diagRead f e:ℝ))*x j) +
          ∑ j : F4, ((facetComplement f i:ℝ)*(facetQ f j:ℝ))*x j := by
        congr 1
        · apply Finset.sum_congr rfl
          intro e _
          dsimp [a,rDot]
          rw [div_eq_mul_inv,Finset.sum_mul,Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          ring
        · rw [rDot,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = ∑ j : F4, ((∑ e : Fin 3, rayR (faceVertex f e) i*(facetQ (adjFacet f e) j:ℝ)/(diagRead f e:ℝ))+
          (facetComplement f i:ℝ)*(facetQ f j:ℝ))*x j := by
        rw [Finset.sum_comm (s := Finset.univ)]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.sum_mul, ← add_mul]
      _ = x i := by
        simp_rw [facet_reader_identity]
        simp
  rw [hz, mul_zero, add_zero] at hsum
  exact hsum.symm

theorem cone_actual_decompose (x : Vec) (hx : Cone x) :
    ∃ c : Vtx → ℝ, (∀ v, 0≤c v) ∧ ∀ i, x i=∑ v, c v*rayR v i := by
  classical
  let ratio : Fin 32 → ℝ := fun f => rDot f x/rDot f originR
  obtain ⟨f,_,hf⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 32)) ratio Finset.univ_nonempty
  let s := ratio f
  have hs : 0≤s := div_nonneg (hx f) (origin_posR f).le
  let y : Vec := fun i => x i-s*originR i
  have hy : Cone y := by
    intro j
    change 0≤rDot j (fun i => x i-s*originR i)
    rw [rDot_sub_smul]
    apply sub_nonneg.mpr
    exact (le_div_iff₀ (origin_posR j)).mp (hf j (Finset.mem_univ j))
  have hz : rDot f y=0 := by
    change rDot f (fun i => x i-s*originR i)=0
    rw [rDot_sub_smul]
    dsimp [s,ratio]
    rw [div_mul_cancel₀ _ (origin_posR f).ne',sub_self]
  obtain ⟨a,ha,he⟩ := facet_decompose y f hy hz
  let c : Vtx → ℝ := fun v => s+∑ e : Fin 3, if faceVertex f e=v then a e else 0
  refine ⟨c,fun v => add_nonneg hs (Finset.sum_nonneg fun e _ => by split <;> simp_all),fun i => ?_⟩
  have h := he i
  change x i-s*originR i=∑ e, a e*rayR (faceVertex f e) i at h
  calc
    x i = s*originR i+∑ e, a e*rayR (faceVertex f e) i := by linarith
    _ = (∑ v : Vtx, s*rayR v i)+∑ e : Fin 3, ∑ v : Vtx,
        (if faceVertex f e=v then a e else 0)*rayR v i := by
      rw [origin_sum, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro e _
      simp_rw [ite_mul,zero_mul]
      simp
    _ = ∑ v : Vtx, c v*rayR v i := by
      rw [Finset.sum_comm (s := Finset.univ)]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      dsimp [c]
      rw [add_mul, Finset.sum_mul]

end D5.S3.LinearAlgebra.RationalCPRankFourCone
