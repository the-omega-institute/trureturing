/- GID: D5/S3/Combinatorics/Probability/CategoricalVertexDenominator
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalVertexDenominator
   mirror-E: none(waiver:active-vertex-denominator)
   anchors: []
   utility: none
   digest: Exact Cramer denominator and normalized simplex ray grid certificates for active stripe vertices. -/
import D5.S3.Combinatorics.Probability.CategoricalNormalizedCoinConductor
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.AffineSpace.Independent

set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalVertexDenominator
open scoped BigOperators
open Matrix
open D5.S3.Combinatorics.Probability.CategoricalPrimitiveFacetDescent
open D5.S3.Combinatorics.Probability.CategoricalNormalizedCoinConductor
open D5.S3.Combinatorics.Probability.FixedAlphabetMarkov

variable {k : ℕ} {I : Type*}

/-- A real closed unit-stripe chamber in the literal integer row presentation. -/
def RealStripe (g : I → Fin k → ℤ) (l : I → ℤ) (v : Fin k → ℝ) : Prop :=
  ∀ i, (l i : ℝ) ≤ ∑ j, (g i j : ℝ)*v j ∧
    (∑ j, (g i j : ℝ)*v j) ≤ (l i : ℝ)+1

/-- Integral positive-denominator Cramer certificate from an actual nonsingular
integer active panel, including either sign of its determinant. -/
theorem integer_cramer_denominator (A : Matrix (Fin k) (Fin k) ℤ) (b : Fin k → ℤ)
    (v : Fin k → ℝ) (hdet : A.det ≠ 0)
    (hsol : ∀ i, ∑ j, (A i j : ℝ)*v j = (b i : ℝ)) :
    ∃ d : ℕ, 0<d ∧ d=A.det.natAbs ∧ ∃ q : Fin k → ℤ,
      ∀ i, (q i : ℝ)=(d : ℝ)*v i := by
  let B := A.map (Int.castRingHom ℝ)
  let bR := fun i => (b i : ℝ)
  let Q := A.cramer b
  let qR := fun i => (Q i : ℝ)
  have hBdet : B.det=(A.det : ℝ) := ((Int.castRingHom ℝ).map_det A).symm
  have hBu : IsUnit B.det := by rw [hBdet]; exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hdet)
  have hv : B *ᵥ v = bR := by funext i; exact hsol i
  have hQ : B *ᵥ qR = (A.det : ℝ) • bR := by
    funext i
    have H := congrFun (Matrix.mulVec_cramer A b) i
    change (∑ j, A i j*Q j)=A.det*b i at H
    change (∑ j, (A i j : ℝ)*(Q j : ℝ))=(A.det : ℝ)*(b i : ℝ)
    exact_mod_cast H
  have hSame : B *ᵥ qR = B *ᵥ ((A.det : ℝ) • v) := by
    rw [hQ,mulVec_smul,hv]
  have H := congrArg (fun z => B⁻¹ *ᵥ z) hSame
  rw [mulVec_mulVec,mulVec_mulVec,nonsing_inv_mul B hBu,one_mulVec,one_mulVec] at H
  have hQr : ∀ i, (Q i : ℝ)=(A.det : ℝ)*v i := fun i => congrFun H i
  refine ⟨A.det.natAbs, Int.natAbs_pos.mpr hdet,rfl,?_⟩
  by_cases hs : 0≤A.det
  · refine ⟨Q,fun i => ?_⟩
    have hd : (A.det.natAbs : ℝ)=(A.det : ℝ) := by
      have hdI : (A.det.natAbs : ℤ)=A.det := Int.natAbs_of_nonneg hs
      simpa only [Int.cast_natCast] using congrArg (fun x : ℤ => (x : ℝ)) hdI
    rw [hd]
    exact hQr i
  · refine ⟨fun i => -Q i, fun i => ?_⟩
    have hd : (A.det.natAbs : ℝ)=-(A.det : ℝ) := by
      have H' := Int.natAbs_of_nonneg (show 0≤-A.det by omega)
      rw [Int.natAbs_neg] at H'
      simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun x : ℤ => (x : ℝ)) H'
    rw [hd,Int.cast_neg,hQr]
    ring

/-- Integer scaling of a real stripe point stays inside the literal closed
integer grid inequalities. -/
theorem stripe_grid_of_scaled_real (g : I → Fin k → ℤ) (l : I → ℤ)
    (v : Fin k → ℝ) (hv : RealStripe g l v) (d : ℕ)
    (q : Fin k → ℤ) (hq : ∀ j, (q j : ℝ)=(d : ℝ)*v j) :
    StripeGrid g l d q := by
  intro i
  have H : ((g i ⬝ᵥ q : ℤ) : ℝ)=(d : ℝ)*(∑ j,(g i j : ℝ)*v j) := by
    simp only [dotProduct,Int.cast_sum,Int.cast_mul,hq,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hlow : (d : ℝ)*(l i : ℝ)≤((g i ⬝ᵥ q : ℤ) : ℝ) := by
    rw [H]
    exact mul_le_mul_of_nonneg_left (hv i).1 (by positivity)
  have hupp : ((g i ⬝ᵥ q : ℤ) : ℝ)≤(d : ℝ)*((l i : ℝ)+1) := by
    rw [H]
    exact mul_le_mul_of_nonneg_left (hv i).2 (by positivity)
  exact ⟨by exact_mod_cast hlow, by exact_mod_cast hupp⟩

/-- Any point having a full independent active row panel with integral endpoints
has a positive integer stripe-grid denominator at most the intrinsic minor bound. -/
theorem active_stripe_vertex_denominator (g : I → Fin k → ℤ) (l : I → ℤ)
    (D : ℕ) (hD : ∀ f : Fin k → I, (Matrix.of (fun i j => g (f i) j) :
      Matrix (Fin k) (Fin k) ℤ).det.natAbs≤D)
    (v : Fin k → ℝ) (hv : RealStripe g l v)
    (f : Fin k → I) (b : Fin k → ℤ)
    (hdet : (Matrix.of (fun i j => g (f i) j) : Matrix (Fin k) (Fin k) ℤ).det≠0)
    (hsol : ∀ i, ∑ j, (g (f i) j : ℝ)*v j = (b i : ℝ)) :
    ∃ d : ℕ, 0<d ∧ d≤D ∧ ∃ q : Fin k → ℤ,
      (∀ j, (q j : ℝ)=(d : ℝ)*v j) ∧ StripeGrid g l d q := by
  obtain ⟨d,hd,heq,q,hq⟩ := integer_cramer_denominator
    (Matrix.of (fun i j => g (f i) j)) b v hdet hsol
  exact ⟨d,hd,heq ▸ hD f,q,hq,stripe_grid_of_scaled_real g l v hv d q hq⟩

/-- A nonsingular augmented real vertex simplex: each column has height one. -/
def augmentedVertices (v : Fin (k+1) → Fin k → ℝ) : Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  Matrix.of (fun c i => (Fin.cons (1:ℝ) (v i) : Fin (k+1)→ℝ) c)

/-- Actual affine independence of the selected vertices implies nonsingularity
of their augmented height-one matrix. -/
theorem augmented_det_of_affineIndependent (v : Fin (k+1) → Fin k → ℝ)
    (hv : AffineIndependent ℝ v) : (augmentedVertices v).det≠0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro a b hab
  let w := a-b
  have hw : augmentedVertices v *ᵥ w=0 := by
    dsimp [w]; rw [mulVec_sub,hab,sub_self]
  have hsum : ∑ i,w i=0 := by
    have H := congrFun hw 0
    simpa [augmentedVertices,mulVec,dotProduct] using H
  have hvec : ∑ i,w i • v i=0 := by
    funext j
    have H := congrFun hw j.succ
    simpa [augmentedVertices,mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using H
  have hW := (affineIndependent_iff_of_fintype ℝ v).mp hv w hsum
    (by rwa [Finset.weightedVSub_eq_linear_combination _ hsum])
  funext i
  exact sub_eq_zero.mp (hW i)

/-- Multiplying each augmented vertex by its positive integral denominator
preserves nonsingularity of the actual lifted ray panel. -/
theorem lifted_ray_det_ne_zero (v : Fin (k+1) → Fin k → ℝ)
    (d : Fin (k+1) → ℕ) (q : Fin (k+1) → Fin k → ℤ)
    (hd : ∀ i, 0<d i) (hq : ∀ i j, (q i j : ℝ)=(d i : ℝ)*v i j)
    (hv : (augmentedVertices v).det≠0) :
    (Matrix.of (fun c i => (Fin.cons (d i : ℤ) (q i) : Fin (k+1)→ℤ) c) :
      Matrix (Fin (k+1)) (Fin (k+1)) ℤ).det≠0 := by
  let M : Matrix (Fin (k+1)) (Fin (k+1)) ℤ :=
    Matrix.of (fun c i => (Fin.cons (d i : ℤ) (q i) : Fin (k+1)→ℤ) c)
  let B := M.map (Int.castRingHom ℝ)
  have heq : B = Matrix.of (fun c i => (d i : ℝ)*augmentedVertices v c i) := by
    ext c i
    cases c using Fin.cases with
    | zero => simp [B,M,augmentedVertices]
    | succ j => simp [B,M,augmentedVertices,hq]
  have hB : B.det≠0 := by
    rw [heq,Matrix.det_mul_row]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (hd i).ne') hv
  have H := (Int.castRingHom ℝ).map_det M
  change (M.det : ℝ)=B.det at H
  exact_mod_cast (H ▸ hB)

/-- Exact common-divisor normalization of positive integer denominators.
The normalized gcd is one, not an additional assumption. -/
theorem normalize_denominators {ι : Type*} [Nonempty ι] (d : ι→ℕ)
    (hd : ∀ i, 0<d i) :
    ∃ h : ℕ, 0<h ∧ ∃ w : ι→ℕ, (∀ i, 0<w i ∧ d i=h*w i) ∧
        Nat.setGcd (Set.range w)=1 := by
  classical
  let h := Nat.setGcd (Set.range d)
  let i₀ : ι := Classical.choice inferInstance
  have hdiv : ∀ i, h ∣ d i := fun i => Nat.setGcd_dvd_of_mem ⟨i,rfl⟩
  have hh : 0<h := by
    by_contra! H
    have hzero : h=0 := by omega
    have hd0 := hdiv i₀
    rw [hzero,zero_dvd_iff] at hd0
    have := hd i₀
    omega
  let w := fun i => d i/h
  have heq : ∀ i, d i=h*w i := fun i => (Nat.mul_div_cancel' (hdiv i)).symm
  have hw : ∀ i, 0<w i := by
    intro i
    by_contra! H
    have H0 : w i=0 := by omega
    have := heq i
    rw [H0,mul_zero] at this
    have := hd i
    omega
  refine ⟨h,hh,w,fun i => ⟨hw i,heq i⟩,?_⟩
  let G := Nat.setGcd (Set.range w)
  have hG : h*G ∣ h := Nat.dvd_setGcd_iff.mpr (by
    rintro a ⟨i,rfl⟩
    obtain ⟨u,hu⟩ := Nat.setGcd_dvd_of_mem (s := Set.range w) (n := w i) ⟨i,rfl⟩
    exact ⟨u,by rw [heq i,hu]; ring⟩)
  obtain ⟨u,hu⟩ := hG
  have hU : G*u=1 := by
    have H : h*(G*u)=h*1 := by rw [← mul_assoc,← hu,mul_one]
    exact Nat.eq_of_mul_eq_mul_left hh H
  exact Nat.dvd_one.mp ⟨u,hU.symm⟩

/-- The finite normalized maximum is a genuine denominator ratio, so the
product of the gcd and this maximum is bounded by the actual denominator cap. -/
theorem normalize_bounded_denominators {ι : Type*} [Fintype ι] [Nonempty ι]
    (d : ι→ℕ) (D : ℕ) (hd : ∀ i, 0<d i) (hD : ∀ i, d i≤D) :
    ∃ h W : ℕ, 0<h ∧ ∃ w : ι→ℕ, (∀ i, 0<w i ∧ d i=h*w i ∧ w i≤W) ∧
      Nat.setGcd (Set.range w)=1 ∧ h*W≤D := by
  classical
  obtain ⟨h,hh,w,hw,hg⟩ := normalize_denominators d hd
  let S := Finset.univ.image w
  have hS : S.Nonempty := Finset.univ_nonempty.image w
  let W := S.max' hS
  have hW : ∀ i, w i≤W := fun i => Finset.le_max' S (w i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have hmem := Finset.max'_mem S hS
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hmem
  refine ⟨h,W,hh,w,fun i => ⟨(hw i).1,(hw i).2,hW i⟩,hg,?_⟩
  change h*(S.max' hS)≤D
  rw [← hi, ← (hw i).2]
  exact hD i

/-- The large-determinant grid theorem with all ray denominators, their
nonsingularity, gcd-one normalization and coin threshold derived from the
actual independent active vertex panels. Geometric existence of those
panels remains explicit. -/
theorem large_determinant_grid_from_active_vertices
    (g : I → Fin k → ℤ) (l : I → ℤ) (D : ℕ)
    (hD : ∀ f : Fin k → I,(Matrix.of (fun i j => g (f i) j) :
      Matrix (Fin k) (Fin k) ℤ).det.natAbs≤D)
    (v : Fin (k+1) → Fin k → ℝ) (hv : ∀ a, RealStripe g l (v a))
    (f : Fin (k+1) → Fin k → I) (b : Fin (k+1) → Fin k → ℤ)
    (hdet : ∀ a,(Matrix.of (fun i j => g (f a i) j) : Matrix (Fin k) (Fin k) ℤ).det≠0)
    (hsol : ∀ a i, ∑ j,(g (f a i) j : ℝ)*v a j=(b a i : ℝ))
    (haug : (augmentedVertices v).det≠0)
    (j₀ m : ℤ) (hj : 2≤j₀) (hdim : (k:ℤ)≤j₀)
    (hDelta : 2*j₀+2≤(D:ℤ)) (hm : ((D:ℤ)-1)*((D:ℤ)-2)≤m) :
    ∃ q : Fin k → ℤ, StripeGrid g l m q := by
  classical
  have H := fun a => active_stripe_vertex_denominator g l D hD (v a) (hv a)
    (f a) (b a) (hdet a) (hsol a)
  choose d hd hD' q hq hgrid using H
  let R := fun i => (Fin.cons (d i : ℤ) (q i) : Fin (k+1)→ℤ)
  have hR : ∀ a, StripeGrid g l (R a 0) (Fin.tail (R a)) := by
    intro a
    simpa [R] using hgrid a
  have hRdet : (Matrix.of (fun c i => R i c) : Matrix (Fin (k+1)) (Fin (k+1)) ℤ).det≠0 :=
    lifted_ray_det_ne_zero v d q hd hq haug
  obtain ⟨h,W,hh,w,hw,hg,hcap⟩ := normalize_bounded_denominators d D hd hD'
  exact normalized_coin_large_determinant_grid g l R hR w (fun i => (hw i).1) hg W
    (fun i => (hw i).2.2) D h j₀ m (by exact_mod_cast hh) hj hdim
    (by exact_mod_cast hcap) hDelta
    (fun i => by simpa [R] using congrArg (fun n : ℕ => (n : ℤ)) (hw i).2.1) hRdet hm

/-- Actual capped categorical table at large determinant, directly from an
affinely independent panel of real stripe vertices with verified full active
integer row panels. The denominator, normalized weights and coin theorem are
now native consequences. The geometric existence of those vertices is separate. -/
theorem actual_capped_marginal_from_active_vertices [Fintype I] {C : Type*}
    {A : C → Type*} [∀ c, DecidableEq (A c)] (lab : ∀ c, I→A c)
    (g : I→Fin (k+1)→ℤ) (T : Matrix (Fin (k+1)) (Fin (k+1)) ℤ)
    (z₀ l U : I→ℤ) (m B : ℤ) (hm : 0≤m)
    (hlo : ∀ i, 0≤z₀ i+l i) (hhi : ∀ i, z₀ i+l i+1≤U i)
    (hker : ∀ c a v, marginal (lab c) (fun i => g i a) v=0)
    (D : ℕ) (hD : ∀ f : Fin k→I,(Matrix.of (fun i j => projected g T (f i) j) :
      Matrix (Fin k) (Fin k) ℤ).det.natAbs≤D)
    (v : Fin (k+1)→Fin k→ℝ)
    (hv : ∀ a, RealStripe (projected g T) (restrictedLower g T l B) (v a))
    (f : Fin (k+1)→Fin k→I) (b : Fin (k+1)→Fin k→ℤ)
    (hdet : ∀ a,(Matrix.of (fun i j => projected g T (f a i) j) : Matrix (Fin k) (Fin k) ℤ).det≠0)
    (hsol : ∀ a i, ∑ j,(projected g T (f a i) j : ℝ)*v a j=(b a i : ℝ))
    (haug : AffineIndependent ℝ v)
    (j₀ : ℤ) (hj : 2≤j₀) (hdim : (k:ℤ)≤j₀)
    (hDelta : 2*j₀+2≤(D:ℤ)) (hsharp : ((D:ℤ)-1)*((D:ℤ)-2)≤m) :
    ∃ z : I→ℤ, (∀ i, 0≤z i ∧ z i≤m*U i) ∧
      ∀ c v, marginal (lab c) z v=m*marginal (lab c) z₀ v := by
  obtain ⟨q,hq⟩ := large_determinant_grid_from_active_vertices (projected g T)
    (restrictedLower g T l B) D hD v hv f b hdet hsol
    (augmented_det_of_affineIndependent v haug) j₀ m hj hdim hDelta hsharp
  exact actual_capped_marginal_facet_lift lab g T z₀ l U m B hm hlo hhi hker q hq

#print axioms integer_cramer_denominator
#print axioms active_stripe_vertex_denominator
#print axioms augmented_det_of_affineIndependent
#print axioms lifted_ray_det_ne_zero
#print axioms normalize_bounded_denominators
#print axioms large_determinant_grid_from_active_vertices
#print axioms actual_capped_marginal_from_active_vertices
end D5.S3.Combinatorics.Probability.CategoricalVertexDenominator
