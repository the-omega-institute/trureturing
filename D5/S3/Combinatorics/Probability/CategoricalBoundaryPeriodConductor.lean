/- GID: D5/S3/Combinatorics/Probability/CategoricalBoundaryPeriodConductor
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalBoundaryPeriodConductor
   mirror-E: none(waiver:exact-boundary-period)
   anchors: []
   utility: none
   digest: Exact signed scale period and relative-face positive conductor. -/
import D5.S3.Combinatorics.Probability.CategoricalOwnLatticeKernel
import Mathlib.LinearAlgebra.Matrix.Adjugate

set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalBoundaryPeriodConductor
open scoped BigOperators
open Matrix
open D5.S3.Combinatorics.Probability.CategoricalOwnLatticeKernel
open D5.S3.Combinatorics.Probability.CategoricalSmallDeterminantConductor
variable {I R : Type*} [Fintype I] [Fintype R]

/-- The signed image-lattice scale predicate, independent of box caps. -/
def SignedScale (A : Matrix R I ℤ) (y : R→ℤ) (m : ℤ) : Prop :=
  ∃ z : I→ℤ,A *ᵥ z=m • y

theorem signedScale_zero (A : Matrix R I ℤ) (y : R→ℤ) : SignedScale A y 0 :=
  ⟨0,by simp⟩

theorem signedScale_sub (A : Matrix R I ℤ) (y : R→ℤ) {m n : ℤ}
    (hm : SignedScale A y m) (hn : SignedScale A y n) : SignedScale A y (m-n) := by
  obtain ⟨z,hz⟩ := hm
  obtain ⟨w,hw⟩ := hn
  exact ⟨z-w,by rw [mulVec_sub,hz,hw,sub_smul]⟩

theorem signedScale_mul (A : Matrix R I ℤ) (y : R→ℤ) {m : ℤ}
    (hm : SignedScale A y m) (q : ℤ) : SignedScale A y (q*m) := by
  obtain ⟨z,hz⟩ := hm
  exact ⟨q • z,by rw [mulVec_smul,hz,mul_smul]⟩

/-- Any nonzero signed representable scale determines one exact least
positive period. Euclidean division proves all and only its multiples. -/
theorem signedScale_exact_period (A : Matrix R I ℤ) (y : R→ℤ)
    (hex : ∃ m : ℕ,0<m ∧ SignedScale A y m) :
    ∃ d : ℕ,0<d ∧ ∀ m : ℤ,SignedScale A y m ↔ (d:ℤ)∣m := by
  classical
  let d := Nat.find hex
  have hd : 0<d ∧ SignedScale A y d := Nat.find_spec hex
  refine ⟨d,hd.1,fun m=>?_⟩
  constructor
  · intro hm
    have hq := signedScale_mul A y hd.2 (m/(d:ℤ))
    have hr := signedScale_sub A y hm hq
    have h0 : 0≤m%(d:ℤ) := Int.emod_nonneg _ (by omega)
    have hd' : (0:ℤ)<d := by exact_mod_cast hd.1
    have hlt : m%(d:ℤ)<d := Int.emod_lt_of_pos _ hd'
    have he : m%(d:ℤ)=m-(m/(d:ℤ))*(d:ℤ) := by
      have H := Int.emod_add_mul_ediv m (d:ℤ); linarith
    rw [← he] at hr
    have hz : m%(d:ℤ)=0 := by
      by_contra H
      let s := (m%(d:ℤ)).toNat
      have hs : (s:ℤ)=m%(d:ℤ) := Int.toNat_of_nonneg h0
      have hs0 : 0<s := by omega
      have hsm : SignedScale A y s := by rw [hs]; exact hr
      have Hm : d≤s := Nat.find_min' hex ⟨hs0,hsm⟩
      omega
    exact Int.dvd_of_emod_eq_zero hz
  · rintro ⟨q,hq⟩
    rw [hq,mul_comm]
    exact signedScale_mul A y hd.2 q

variable {s t : ℕ}

/-- Exact concatenation of a free image lattice basis and a complementary
integer column panel. -/
def boundaryCompletion (E : Matrix (Coord s t) (Fin s) ℤ)
    (C : Matrix (Coord s t) (Fin t) ℤ) : Matrix (Coord s t) (Coord s t) ℤ :=
  Matrix.of (fun i j=>Sum.elim (E i) (C i) j)

theorem completion_real_chart
    (E : Matrix (Coord s t) (Fin s) ℤ) (C : Matrix (Coord s t) (Fin t) ℤ)
    (x : Fin s→ℝ) :
    (boundaryCompletion E C).map (Int.castRingHom ℝ) *ᵥ Sum.elim x (fun _=>0)=
      E.map (Int.castRingHom ℝ) *ᵥ x := by
  funext i
  simp [boundaryCompletion,mulVec,dotProduct,Fintype.sum_sum_type]

/-- For a residual integral target in the real free image span, a
nonsingular integral complementary panel gives a positive signed scale
equal to its absolute determinant. The unused complementary coordinates
of the adjugate witness vanish by the real inverse. -/
theorem completion_signed_scale
    (E : Matrix (Coord s t) (Fin s) ℤ) (C : Matrix (Coord s t) (Fin t) ℤ)
    (hdet : (boundaryCompletion E C).det≠0)
    (y : Coord s t→ℤ) (x : Fin s→ℝ)
    (hx : E.map (Int.castRingHom ℝ) *ᵥ x=(fun i=>(y i:ℝ))) :
    SignedScale E y (boundaryCompletion E C).det.natAbs := by
  let M := boundaryCompletion E C
  let z := M.adjugate *ᵥ y
  have hZ : M *ᵥ z=M.det • y := by
    dsimp [z]
    rw [mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec]
  let Mr := M.map (Int.castRingHom ℝ)
  have hMr : Mr.det≠0 := by
    have H : Mr.det=(M.det:ℝ) := by exact (RingHom.map_det (Int.castRingHom ℝ) M).symm
    rw [H]; exact_mod_cast hdet
  have hCast : Mr *ᵥ (fun i=>(z i:ℝ))=(M.det:ℝ) • (fun i=>(y i:ℝ)) := by
    funext i
    have H := congrFun hZ i
    change (∑ j,(M i j:ℝ)*(z j:ℝ))=(M.det:ℝ)*(y i:ℝ)
    exact_mod_cast H
  have hX : Mr *ᵥ ((M.det:ℝ) • Sum.elim x (fun _=>0))=
      (M.det:ℝ) • (fun i=>(y i:ℝ)) := by
    rw [mulVec_smul,completion_real_chart E C x,hx]
  have hEq := Matrix.mulVec_injective_of_det_ne_zero hMr (hCast.trans hX.symm)
  have hz0 (i : Fin t) : z (Sum.inr i)=0 := by
    have H := congrFun hEq (Sum.inr i)
    simpa using H
  have hE : E *ᵥ (fun i=>z (Sum.inl i))=M.det • y := by
    rw [← hZ]
    funext i
    simp [M,boundaryCompletion,mulVec,dotProduct,Fintype.sum_sum_type,hz0]
  by_cases hsgn : 0≤M.det
  · refine ⟨fun i=>z (Sum.inl i),?_⟩
    rwa [Int.natAbs_of_nonneg hsgn]
  · refine ⟨fun i=>-z (Sum.inl i),?_⟩
    rw [show (fun i=>-z (Sum.inl i))=-(fun i=>z (Sum.inl i)) by rfl,mulVec_neg,hE]
    have H : (M.det.natAbs:ℤ)=-M.det := by omega
    rw [H,neg_smul]

/-- The completed original full determinant equals the product of the
complementary panel determinant and the selected intrinsic face minor. -/
theorem boundary_completion_determinant_product
    (E : Matrix (Coord s t) (Fin s) ℤ) (C : Matrix (Coord s t) (Fin t) ℤ)
    (B : Matrix (Fin s) (Fin s) ℤ) :
    (boundaryCompletion (E*B) C).det.natAbs=
      (boundaryCompletion E C).det.natAbs*B.det.natAbs := by
  have H : boundaryCompletion (E*B) C=
      boundaryCompletion E C * Matrix.fromBlocks B 0 0 (1 : Matrix (Fin t) (Fin t) ℤ) := by
    ext i j
    cases j <;> simp [boundaryCompletion,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply,
      Finset.sum_ite_eq']
  rw [H,det_mul,det_fromBlocks_zero₁₂,det_one,mul_one,Int.natAbs_mul]

/-- The sharp normalized tail bound for a face matrix with exact period
and an explicit full determinant budget. The arithmetic is independent
of rank and does not require the period to divide the original bound. -/
theorem boundary_normalized_conductor_bound (Δ d δ : ℕ) (hd : 1≤d) (hδ : 1≤δ)
    (hprod : d*δ≤Δ) : positiveConductor δ≤positiveConductor (Δ/d) := by
  have hle : δ≤Δ/d := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using hprod)
  have hA : (1:ℤ)≤δ := by exact_mod_cast hδ
  have hB : (δ:ℤ)≤((Δ/d:ℕ):ℤ) := by exact_mod_cast hle
  unfold positiveConductor
  apply max_le_max le_rfl
  by_cases hsmall : δ≤2
  · have hC : ((δ:ℤ)-1)*((δ:ℤ)-2)=0 := by interval_cases δ <;> norm_num at *
    rw [hC]
    have hB1 : (1:ℤ)≤(Δ/d:ℕ) := by linarith
    by_cases hB2 : Δ/d≤1
    · have H : Δ/d=1 := by omega
      simp [H]
    · have hB2' : (2:ℤ)≤(Δ/d:ℕ) := by exact_mod_cast (show 2≤Δ/d by omega)
      exact mul_nonneg (by linarith) (by linarith)
  · have hA3 : (3:ℤ)≤δ := by exact_mod_cast (show 3≤δ by omega)
    nlinarith [mul_nonneg (show 0≤((Δ/d:ℕ):ℤ)-δ by omega)
      (show 0≤((Δ/d:ℕ):ℤ)+(δ:ℤ)-3 by omega)]

/-- A generic normalized relative-face conductor for a signed-scale
period. The real residual is represented in genuine free lattice
coordinates, scaled by d, with strict caps. -/
theorem relative_face_normalized_conductor {k : ℕ} {J : Type*} [Fintype J]
    (B : Matrix (Fin s) J ℤ) (hcard : Fintype.card J=s+k)
    (hB : Function.Surjective B.mulVec) (δ : ℕ) (hδ : 1≤δ)
    (hminor : ∀ f : Fin s→J,(Matrix.of (fun i j=>B i (f j)) : Matrix (Fin s) (Fin s) ℤ).det.natAbs≤δ)
    (E : Matrix R (Fin s) ℤ)
    (d : ℕ) (hd : 1≤d) (y : R→ℤ) (yd : Fin s→ℤ)
    (hy : E *ᵥ yd=(d:ℤ) • y)
    (cap : J→ℤ) (x : J→ℝ)
    (hx : B.map (Int.castRingHom ℝ) *ᵥ x=(fun i=>(yd i:ℝ)))
    (hpos : ∀ j,0<x j ∧ x j<((d:ℤ)*cap j:ℤ))
    (q : ℤ) (hq : positiveConductor δ≤q) :
    ∃ z : J→ℤ,(∀ j,0≤z j ∧ z j≤((d:ℤ)*q)*cap j) ∧
      (E*B) *ᵥ z=((d:ℤ)*q) • y := by
  obtain ⟨z,hz,he⟩ := own_lattice_positive_box_conductor B hcard hB δ hδ hminor yd
    (fun j=>(d:ℤ)*cap j) x hx hpos q hq
  refine ⟨z,fun j=>⟨(hz j).1,?_⟩,?_⟩
  · have H := (hz j).2; nlinarith
  · rw [← mulVec_mulVec,he,mulVec_smul,hy,smul_smul,mul_comm q]


theorem completion_left_real_injective (E : Matrix (Coord s t) (Fin s) ℤ)
    (C : Matrix (Coord s t) (Fin t) ℤ) (hdet : (boundaryCompletion E C).det≠0) :
    Function.Injective (E.map (Int.castRingHom ℝ)).mulVec := by
  intro x y h
  have hMr : ((boundaryCompletion E C).map (Int.castRingHom ℝ)).det≠0 := by
    have H : ((boundaryCompletion E C).map (Int.castRingHom ℝ)).det=((boundaryCompletion E C).det:ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) (boundaryCompletion E C)).symm
    rw [H]
    exact_mod_cast hdet
  have H := Matrix.mulVec_injective_of_det_ne_zero hMr
    ((completion_real_chart E C x).trans (h.trans (completion_real_chart E C y).symm))
  funext i
  exact congrFun H (Sum.inl i)

/-- A signed scale in the free lattice is exactly a signed scale in any
surjective intrinsic face coordinate presentation. -/
theorem signedScale_factor_iff {J : Type*} [Fintype J]
    (E : Matrix R (Fin s) ℤ) (B : Matrix (Fin s) J ℤ)
    (hB : Function.Surjective B.mulVec) (y : R→ℤ) (m : ℤ) :
    SignedScale (E*B) y m ↔ SignedScale E y m := by
  constructor
  · rintro ⟨z,h⟩
    exact ⟨B *ᵥ z,by rwa [mulVec_mulVec]⟩
  · rintro ⟨v,h⟩
    obtain ⟨z,hz⟩ := hB v
    exact ⟨z,by rwa [← mulVec_mulVec,hz]⟩

/-- Manuscript “Sharp boundary scale conductor for intrinsic integer boxes,
including literal categorical cactus carriers”, DAG_BOUNDARY_SCALE_SHARP.md,
blob b890791a5d4d00434bfd409146262ebb3edcf174,
commit 23771bd61a1501a07417b6b58fd2fbfa4206306d, relative-face boundary theorem with a genuine integral complementary
panel certificate. Every signed scale is a multiple of the exact least
positive period; the positive-box theorem gives every allowed scale
above the normalized determinant-only threshold. -/
theorem boundary_relative_face_period_conductor {k : ℕ} {J : Type*} [Fintype J]
    (E : Matrix (Coord s t) (Fin s) ℤ) (C : Matrix (Coord s t) (Fin t) ℤ)
    (hdet : (boundaryCompletion E C).det≠0)
    (B : Matrix (Fin s) J ℤ) (hcard : Fintype.card J=s+k)
    (hB : Function.Surjective B.mulVec) (δ Δ : ℕ) (hδ : 1≤δ)
    (hminor : ∀ f : Fin s→J,(Matrix.of (fun i j=>B i (f j)) : Matrix (Fin s) (Fin s) ℤ).det.natAbs≤δ)
    (hbudget : (boundaryCompletion E C).det.natAbs*δ≤Δ)
    (y : Coord s t→ℤ) (cap : J→ℤ) (x : J→ℝ)
    (hx : (E*B).map (Int.castRingHom ℝ) *ᵥ x=(fun i=>(y i:ℝ)))
    (hpos : ∀ j,0<x j ∧ x j<(cap j:ℝ)) :
    ∃ d : ℕ, 0<d ∧ d*δ≤Δ ∧
      (∀ m : ℤ,SignedScale (E*B) y m ↔ (d:ℤ)∣m) ∧
      (∀ q : ℤ,positiveConductor (Δ/d)≤q→
        ∃ z : J→ℤ,(∀ j,0≤z j ∧ z j≤((d:ℤ)*q)*cap j) ∧
          (E*B) *ᵥ z=((d:ℤ)*q) • y) := by
  let N := (boundaryCompletion E C).det.natAbs
  have hN : 0<N := by dsimp [N]; omega
  have hX : E.map (Int.castRingHom ℝ) *ᵥ (B.map (Int.castRingHom ℝ) *ᵥ x)=(fun i=>(y i:ℝ)) := by
    rw [mulVec_mulVec,← Matrix.map_mul]
    exact hx
  have hNscale : SignedScale E y N := completion_signed_scale E C hdet y _ hX
  obtain ⟨d,hd,hperiod⟩ := signedScale_exact_period E y ⟨N,hN,hNscale⟩
  have hdN : d≤N := Nat.le_of_dvd hN (by exact_mod_cast (hperiod N).mp hNscale)
  have hdδ : d*δ≤Δ := (Nat.mul_le_mul_right δ hdN).trans hbudget
  refine ⟨d,hd,hdδ,fun m=>(signedScale_factor_iff E B hB y m).trans (hperiod m),?_⟩
  intro q hq
  obtain ⟨yd,hy⟩ := (hperiod d).mpr (dvd_refl _)
  have hY : E.map (Int.castRingHom ℝ) *ᵥ (fun i=>(yd i:ℝ))=
      (d:ℝ) • (fun i=>(y i:ℝ)) := by
    funext i
    have H := congrFun hy i
    change (∑ j,(E i j:ℝ)*(yd j:ℝ))=(d:ℝ)*(y i:ℝ)
    exact_mod_cast H
  let xd := (d:ℝ) • x
  have hxD : B.map (Int.castRingHom ℝ) *ᵥ xd=(fun i=>(yd i:ℝ)) := by
    apply completion_left_real_injective E C hdet
    rw [hY]
    unfold xd
    rw [mulVec_smul,mulVec_smul,hX]
  have hpD (j : J) : 0<xd j ∧ xd j<((d:ℤ)*cap j:ℤ) := by
    have H : (0:ℝ)<d := by exact_mod_cast hd
    change 0<(d:ℝ)*x j ∧ (d:ℝ)*x j<(((d:ℤ)*cap j:ℤ):ℝ)
    rw [Int.cast_mul,Int.cast_natCast]
    exact ⟨mul_pos H (hpos j).1,mul_lt_mul_of_pos_left (hpos j).2 H⟩
  exact relative_face_normalized_conductor B hcard hB δ hδ hminor E d (by omega) y yd hy cap xd hxD hpD q
    ((boundary_normalized_conductor_bound Δ d δ (by omega) hδ hdδ).trans hq)

#print axioms boundary_relative_face_period_conductor
#print axioms signedScale_exact_period
#print axioms completion_signed_scale
#print axioms boundary_completion_determinant_product
#print axioms boundary_normalized_conductor_bound
#print axioms relative_face_normalized_conductor
end D5.S3.Combinatorics.Probability.CategoricalBoundaryPeriodConductor
