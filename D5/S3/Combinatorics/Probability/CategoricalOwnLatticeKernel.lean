/- GID: D5/S3/Combinatorics/Probability/CategoricalOwnLatticeKernel
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalOwnLatticeKernel
   mirror-E: none(waiver:own-lattice-integer-kernel-conductor)
   anchors: []
   utility: none
   digest: Surjective intrinsic integer matrix kernel chart and complementary determinant transport. -/
import D5.S3.Combinatorics.Probability.CategoricalPositiveBoxConductor
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Matrix.Block

set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalOwnLatticeKernel
open scoped BigOperators
open Matrix Set
open D5.S3.Combinatorics.Probability.CategoricalPrimitiveFacetDescent
open D5.S3.Combinatorics.Probability.CategoricalPositiveBoxConductor
open D5.S3.Combinatorics.Probability.CategoricalSmallDeterminantConductor
open D5.S3.Combinatorics.Probability.CategoricalStripeVertexGeometry
open D5.S3.Combinatorics.Probability.FixedAlphabetMarkov

abbrev Coord (r k : ℕ) := Fin r⊕Fin k
variable {r k : ℕ}

/-- The square split coordinate projection onto the intrinsic image lattice. -/
def leftProjection : Matrix (Fin r) (Coord r k) ℤ :=
  Matrix.of fun i c => if c=Sum.inl i then 1 else 0

/-- Integral right inverse from literal preimages of the standard image basis. -/
def rightInverseFromBasis (p : Fin r→Coord r k→ℤ) : (Fin r→ℤ)→ₗ[ℤ] (Coord r k→ℤ) where
  toFun y := ∑ i,y i • p i
  map_add' x y := by simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul,RingHom.id_apply]

private theorem standard_coordinate_sum {n : ℕ} (x : Fin n→ℤ) :
    (∑ i,x i • Pi.single i (1:ℤ))=x := by
  funext i
  simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,mul_ite]

/-- A split surjective integer linear map gives the actual direct product
of its image lattice and its integral kernel. -/
def splitSurjection (F : (Coord r k→ℤ)→ₗ[ℤ] (Fin r→ℤ))
    (R : (Fin r→ℤ)→ₗ[ℤ] (Coord r k→ℤ)) (hFR : ∀ y,F (R y)=y) :
    (Coord r k→ℤ) ≃ₗ[ℤ] (Fin r→ℤ)×F.ker where
  toFun v := (F v,⟨v-R (F v),by change F (v-R (F v))=0; rw [map_sub,hFR,sub_self]⟩)
  invFun z := R z.1+z.2.1
  left_inv v := by simp
  right_inv z := by
    rcases z with ⟨y,u⟩
    have hu : F u.1=0 := u.2
    have H : F (R y+u.1)=y := by rw [map_add,hFR,hu,add_zero]
    apply Prod.ext
    · exact H
    · apply Subtype.ext
      change R y+u.1-R (F (R y+u.1))=u.1
      rw [H]
      abel
  map_add' v w := by
    apply Prod.ext
    · exact map_add F v w
    · apply Subtype.ext
      change v+w-R (F (v+w))=(v-R (F v))+(w-R (F w))
      rw [map_add,map_add]; abel
  map_smul' a v := by
    apply Prod.ext
    · exact map_smul F a v
    · apply Subtype.ext
      change a • v-R (F (a • v))=a • (v-R (F v))
      rw [map_smul,map_smul,smul_sub]

/-- Surjective integral matrix in its own image lattice admits a genuine
integral unimodular split coordinate system, with kernel columns on the right. -/
theorem own_lattice_split_matrix (D : Matrix (Fin r) (Coord r k) ℤ)
    (hsurj : Function.Surjective D.mulVec) :
    ∃ U S : Matrix (Coord r k) (Coord r k) ℤ, U*S=1 ∧ S*U=1 ∧
      D*U=leftProjection := by
  classical
  let F := D.mulVecLin
  have hF : Function.Surjective F := hsurj
  choose p hp using fun i : Fin r => hF (Pi.single i (1:ℤ))
  let R := rightInverseFromBasis p
  have hFR : ∀ y,F (R y)=y := by
    intro y
    change F (∑ i,y i • p i)=y
    rw [map_sum]
    simp_rw [map_smul,hp]
    exact standard_coordinate_sum y
  let E₀ := splitSurjection F R hFR
  have hkerRank : Module.finrank ℤ F.ker=k := by
    have H := E₀.finrank_eq
    rw [Module.finrank_prod,Module.finrank_fin_fun,Module.finrank_fintype_fun_eq_card,
      Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at H
    omega
  let B := (Module.Free.chooseBasis ℤ F.ker).reindex
    (Fintype.equivFinOfCardEq ((Module.finrank_eq_card_chooseBasisIndex ℤ F.ker).symm.trans hkerRank))
  let E := E₀ ≪≫ₗ ((LinearEquiv.refl ℤ (Fin r→ℤ)).prodCongr B.equivFun) ≪≫ₗ
    (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin k) ℤ ℤ).symm
  have hE (v : Coord r k→ℤ) (i : Fin r) : E v (Sum.inl i)=F v i := by rfl
  let U := E.symm.toLinearMap.toMatrix'
  let S := E.toLinearMap.toMatrix'
  refine ⟨U,S,?_,?_,?_⟩
  · have H : E.symm.toLinearMap.comp E.toLinearMap=LinearMap.id := by
      apply LinearMap.ext; intro v; exact E.symm_apply_apply v
    change E.symm.toLinearMap.toMatrix'*E.toLinearMap.toMatrix'=1
    rw [← LinearMap.toMatrix'_comp,H,LinearMap.toMatrix'_id]
  · have H : E.toLinearMap.comp E.symm.toLinearMap=LinearMap.id := by
      apply LinearMap.ext; intro v; exact E.apply_symm_apply v
    change E.toLinearMap.toMatrix'*E.symm.toLinearMap.toMatrix'=1
    rw [← LinearMap.toMatrix'_comp,H,LinearMap.toMatrix'_id]
  · have hEval (z : Coord r k→ℤ) (i : Fin r) : ((D*U) *ᵥ z) i=z (Sum.inl i) := by
      rw [← mulVec_mulVec]
      change F (E.symm.toLinearMap.toMatrix' *ᵥ z) i=_
      rw [LinearMap.toMatrix'_mulVec,← hE]
      simp
    ext i c
    have H := hEval (Pi.single c (1:ℤ)) i
    simp [mulVec,dotProduct,Pi.single_apply,mul_ite,leftProjection] at H ⊢
    simpa [eq_comm] using H

/-- Actual row matrix of the right kernel coordinate columns. -/
def kernelRows (U : Matrix (Coord r k) (Coord r k) ℤ) (i : Coord r k) (j : Fin k) : ℤ :=
  U i (Sum.inr j)

/-- The integral inverse gives full intrinsic row-lattice generation of the
kernel columns, not merely a real spanning assumption. -/
theorem kernel_rows_intrinsic_generation
    (U S : Matrix (Coord r k) (Coord r k) ℤ) (hSU : S*U=1) :
    ∀ v : Fin k→ℤ,∃ w : Coord r k→ℤ,∀ j,(∑ i,w i*kernelRows U i j)=v j := by
  intro v
  let z : Coord r k→ℤ := Sum.elim (fun _=>0) v
  let w := z ᵥ* S
  have H : w ᵥ* U=z := by unfold w; rw [vecMul_vecMul,hSU,vecMul_one]
  exact ⟨w,fun j=>congrFun H (Sum.inr j)⟩

/-- The actual integral kernel columns annihilate the original surjective
matrix, as an exact matrix identity. -/
theorem kernel_rows_annihilate (D : Matrix (Fin r) (Coord r k) ℤ)
    (U : Matrix (Coord r k) (Coord r k) ℤ) (hDU : D*U=leftProjection) :
    D * (Matrix.of (kernelRows U) : Matrix (Coord r k) (Fin k) ℤ)=0 := by
  ext i j
  have H := congrFun (congrFun hDU i) (Sum.inr j)
  simpa [Matrix.mul_apply,kernelRows,leftProjection] using H

/-- Real extension of the integral split chart represents every true real
solution of the original matrix equation relative to a signed integer witness. -/
theorem real_kernel_chart_representation
    (D : Matrix (Fin r) (Coord r k) ℤ)
    (U S : Matrix (Coord r k) (Coord r k) ℤ) (hUS : U*S=1)
    (hDU : D*U=leftProjection) (y : Fin r→ℤ) (z₀ : Coord r k→ℤ)
    (hz : D *ᵥ z₀=y) (x : Coord r k→ℝ)
    (hx : D.map (Int.castRingHom ℝ) *ᵥ x=(fun i => (y i:ℝ))) :
    ∃ t : Fin k→ℝ,∀ i,x i=(z₀ i:ℝ)+rowFunctional (kernelRows U) i t := by
  let Dr := D.map (Int.castRingHom ℝ)
  let Ur := U.map (Int.castRingHom ℝ)
  let Sr := S.map (Int.castRingHom ℝ)
  let zR : Coord r k→ℝ := fun i => (z₀ i:ℝ)
  have hDrz : Dr *ᵥ zR=fun i => (y i:ℝ) := by
    funext i
    have H := congrFun hz i
    change (∑ j,D i j*z₀ j)=y i at H
    change (∑ j,(D i j:ℝ)*(z₀ j:ℝ))=(y i:ℝ)
    exact_mod_cast H
  have hDrU : Dr*Ur=(leftProjection : Matrix (Fin r) (Coord r k) ℤ).map (Int.castRingHom ℝ) := by
    unfold Dr Ur; rw [← Matrix.map_mul,hDU]
  have hUrS : Ur*Sr=1 := by unfold Ur Sr; rw [← Matrix.map_mul,hUS]; simp
  let a := Sr *ᵥ (x-zR)
  have ha : Ur *ᵥ a=x-zR := by unfold a; rw [mulVec_mulVec,hUrS,one_mulVec]
  have hzero : Dr *ᵥ (x-zR)=0 := by rw [mulVec_sub,hx,hDrz,sub_self]
  have hPa : (leftProjection : Matrix (Fin r) (Coord r k) ℤ).map (Int.castRingHom ℝ) *ᵥ a=0 := by
    rw [← hDrU,← mulVec_mulVec,ha,hzero]
  have hLeft : ∀ i : Fin r,a (Sum.inl i)=0 := by
    intro i
    have H := congrFun hPa i
    simpa [leftProjection,mulVec,dotProduct,Fintype.sum_sum_type,Matrix.map_apply] using H
  let t : Fin k→ℝ := fun j=>a (Sum.inr j)
  refine ⟨t,fun i=>?_⟩
  have H := congrFun ha i
  change (∑ j,(U i j:ℝ)*a j)=x i-(z₀ i:ℝ) at H
  rw [Fintype.sum_sum_type] at H
  simp [hLeft,kernelRows,rowFunctional,t] at H ⊢
  linarith

/-- An injective selection of k coordinates has a complementary selection of
r coordinates giving a complete coordinate permutation. -/
theorem complete_right_coordinate_selection (f : Fin k→Coord r k) (hf : Function.Injective f) :
    ∃ e : Coord r k ≃ Coord r k, ∀ j,e (Sum.inr j)=f j := by
  classical
  let T := Set.range f
  let ef : Fin k ≃ T := Equiv.ofInjective f hf
  letI : Fintype T := Fintype.ofFinite _
  letI : Fintype (Tᶜ : Set (Coord r k)) := Fintype.ofFinite _
  have hT : Fintype.card T=k := by rw [← Fintype.card_congr ef,Fintype.card_fin]
  have H := Fintype.card_congr (Equiv.Set.sumCompl T)
  have hC : Fintype.card (Tᶜ : Set (Coord r k))=r := by
    rw [Fintype.card_sum,hT,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at H
    omega
  let ec : Fin r ≃ (Tᶜ : Set (Coord r k)) := (Fintype.equivFinOfCardEq hC).symm
  let e := (ec.sumCongr ef).trans ((Equiv.sumComm _ _).trans (Equiv.Set.sumCompl T))
  exact ⟨e,fun j => rfl⟩

/-- Exact absolute complementary-minor identity for any full coordinate
permutation of the integral split chart. -/
theorem complementary_minor_exact
    (D : Matrix (Fin r) (Coord r k) ℤ)
    (U S : Matrix (Coord r k) (Coord r k) ℤ) (hUS : U*S=1)
    (hDU : D*U=leftProjection) (e : Coord r k≃Coord r k) :
    (Matrix.of (fun i j=>kernelRows U (e (Sum.inr i)) j) :
      Matrix (Fin k) (Fin k) ℤ).det.natAbs =
    (Matrix.of (fun i j=>D i (e (Sum.inl j))) : Matrix (Fin r) (Fin r) ℤ).det.natAbs := by
  classical
  let f : Fin k→Coord r k := fun j=>e (Sum.inr j)
  let G : Matrix (Fin k) (Fin k) ℤ := Matrix.of (fun i j=>kernelRows U (f i) j)
  change G.det.natAbs=_
  have hf : Function.Injective f := fun i j h=>Sum.inr.inj (e.injective h)
  have he : ∀ j,e (Sum.inr j)=f j := fun _=>rfl
  let B : Matrix (Coord r k) (Coord r k) ℤ := Matrix.of (fun a c =>
    Sum.elim (fun i => D i c) (fun j => if c=f j then 1 else 0) a)
  let Uleft : Matrix (Fin k) (Fin r) ℤ := Matrix.of (fun i j => U (f i) (Sum.inl j))
  have hBU : B*U=Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℤ) 0 Uleft G := by
    ext a c
    cases a with
    | inl i =>
      cases c with
      | inl j =>
        have H := congrFun (congrFun hDU i) (Sum.inl j)
        simpa [B,Matrix.mul_apply,leftProjection,Matrix.one_apply,eq_comm] using H
      | inr j =>
        have H := congrFun (congrFun hDU i) (Sum.inr j)
        simpa [B,Matrix.mul_apply,leftProjection] using H
    | inr i =>
      cases c <;> simp [B,Matrix.mul_apply,Uleft,G,kernelRows,Finset.sum_ite_eq']
  have hDetBU : (B*U).det=G.det := by
    rw [hBU,det_fromBlocks_zero₁₂,det_one,one_mul]
  have hUabs : U.det.natAbs=1 := by
    have H : U.det.natAbs*S.det.natAbs=1 := by
      rw [← Int.natAbs_mul,←det_mul,hUS,det_one]; rfl
    exact Nat.dvd_one.mp ⟨S.det.natAbs,H.symm⟩
  have hAbs : G.det.natAbs=B.det.natAbs := by
    rw [← hDetBU,det_mul,Int.natAbs_mul,hUabs,mul_one]
  let Aleft : Matrix (Fin r) (Fin r) ℤ := Matrix.of (fun i j => D i (e (Sum.inl j)))
  let Aright : Matrix (Fin r) (Fin k) ℤ := Matrix.of (fun i j => D i (f j))
  have hBe : B.submatrix id e=Matrix.fromBlocks Aleft Aright 0 (1 : Matrix (Fin k) (Fin k) ℤ) := by
    ext a c
    cases a with
    | inl i => cases c <;> simp [B,Aleft,Aright,he]
    | inr i =>
      cases c with
      | inl j =>
        have H : e (Sum.inl j)≠f i := by
          rw [← he i]; exact fun h => Sum.inl_ne_inr (e.injective h)
        simp [B,H]
      | inr j => simp [B,he,hf.eq_iff,Matrix.one_apply,eq_comm]
  have hDetBe : (B.submatrix id e).det=Aleft.det := by
    rw [hBe,det_fromBlocks_zero₂₁,det_one,mul_one]
  have hNatAbs : (B.submatrix id e).det.natAbs=B.det.natAbs := by
    have H := Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl (Coord r k)) e B
    apply Int.ofNat.inj
    change ((B.submatrix id e).det.natAbs : ℤ)=(B.det.natAbs : ℤ)
    rw [Int.natCast_natAbs,Int.natCast_natAbs]
    exact H

  rw [hAbs,← hNatAbs,hDetBe]

/-- Complementary full minors: every full kernel-row minor is bounded by the
original intrinsic full-row minor bound, using the exact complementary
identity. -/
theorem kernel_complementary_full_minor_bound
    (D : Matrix (Fin r) (Coord r k) ℤ)
    (U S : Matrix (Coord r k) (Coord r k) ℤ) (hUS : U*S=1)
    (hDU : D*U=leftProjection) (Δ : ℕ)
    (hD : ∀ f : Fin r→Coord r k,(Matrix.of (fun i j => D i (f j)) :
      Matrix (Fin r) (Fin r) ℤ).det.natAbs≤Δ) :
    ∀ f : Fin k→Coord r k,(Matrix.of (fun i j => kernelRows U (f i) j) :
      Matrix (Fin k) (Fin k) ℤ).det.natAbs≤Δ := by
  classical
  intro f
  let G : Matrix (Fin k) (Fin k) ℤ := Matrix.of (fun i j => kernelRows U (f i) j)
  change G.det.natAbs≤Δ
  by_cases hf : Function.Injective f
  · obtain ⟨e,he⟩ := complete_right_coordinate_selection f hf
    have H := complementary_minor_exact D U S hUS hDU e
    simp_rw [he] at H
    change G.det.natAbs=_ at H
    rw [H]
    exact hD _
  · unfold Function.Injective at hf
    push Not at hf
    obtain ⟨a,b,hab,hne⟩ := hf
    have H : G a=G b := by funext c; simp [G,hab]
    rw [det_zero_of_row_eq hne H]
    exact Nat.zero_le _

/-- Complete positive own-lattice box conductor for a surjective integer
matrix, in standard coordinates split into rank and nullity. The original
real strict box witness supplies every kernel-chart hypothesis. -/
theorem own_lattice_positive_box_sum_coordinates
    (D : Matrix (Fin r) (Coord r k) ℤ) (hsurj : Function.Surjective D.mulVec)
    (Δ : ℕ) (hΔ : 1≤Δ)
    (hD : ∀ f : Fin r→Coord r k,(Matrix.of (fun i j => D i (f j)) :
      Matrix (Fin r) (Fin r) ℤ).det.natAbs≤Δ)
    (y : Fin r→ℤ) (cap : Coord r k→ℤ) (x : Coord r k→ℝ)
    (hx : D.map (Int.castRingHom ℝ) *ᵥ x=(fun i=>(y i:ℝ)))
    (hpos : ∀ i,0<x i ∧ x i<(cap i:ℝ)) (m : ℤ) (hm : positiveConductor Δ≤m) :
    ∃ z : Coord r k→ℤ, (∀ i,0≤z i ∧ z i≤m*cap i) ∧ D *ᵥ z=m • y := by
  obtain ⟨U,S,hUS,hSU,hDU⟩ := own_lattice_split_matrix D hsurj
  obtain ⟨z₀,hz⟩ := hsurj y
  obtain ⟨t,ht⟩ := real_kernel_chart_representation D U S hUS hDU y z₀ hz x hx
  have hbox : StrictBox (kernelRows U) z₀ cap t := by
    intro i; rw [← ht i]; exact hpos i
  obtain ⟨q,hq⟩ := positive_box_kernel_grid (kernelRows U) z₀ cap Δ hΔ
    (kernel_rows_intrinsic_generation U S hSU)
    (kernel_complementary_full_minor_bound D U S hUS hDU Δ hD) t hbox m hm
  let z := actualGridTable (kernelRows U) z₀ m q
  refine ⟨z,hq,?_⟩
  have hZ : z=m • z₀+(Matrix.of (kernelRows U) : Matrix (Coord r k) (Fin k) ℤ)*ᵥ q := by
    funext i; rfl
  rw [hZ,mulVec_add,mulVec_smul,hz,mulVec_mulVec,kernel_rows_annihilate D U hDU,
    zero_mulVec,add_zero]

/-- Complete positive own-lattice box conductor for arbitrary finite column
index type of cardinality rank plus nullity. This is the actual original
integer matrix upper theorem, not a merely assumed kernel-chart theorem. -/
theorem own_lattice_positive_box_conductor {I : Type*} [Fintype I]
    (D : Matrix (Fin r) I ℤ) (hcard : Fintype.card I=r+k)
    (hsurj : Function.Surjective D.mulVec) (Δ : ℕ) (hΔ : 1≤Δ)
    (hD : ∀ f : Fin r→I,(Matrix.of (fun i j => D i (f j)) : Matrix (Fin r) (Fin r) ℤ).det.natAbs≤Δ)
    (y : Fin r→ℤ) (cap : I→ℤ) (x : I→ℝ)
    (hx : D.map (Int.castRingHom ℝ) *ᵥ x=(fun i=>(y i:ℝ)))
    (hpos : ∀ i,0<x i ∧ x i<(cap i:ℝ)) (m : ℤ) (hm : positiveConductor Δ≤m) :
    ∃ z : I→ℤ, (∀ i,0≤z i ∧ z i≤m*cap i) ∧ D *ᵥ z=m • y := by
  classical
  let e : Coord r k ≃ I := Fintype.equivOfCardEq (by simpa using hcard.symm)
  let D' : Matrix (Fin r) (Coord r k) ℤ := Matrix.of (fun i j=>D i (e j))
  have hsurj' : Function.Surjective D'.mulVec := by
    intro y'
    obtain ⟨z,hz⟩ := hsurj y'
    refine ⟨fun i=>z (e i),?_⟩
    funext i
    rw [← congrFun hz i]
    change (∑ j,D i (e j)*z (e j))=∑ j,D i j*z j
    exact e.sum_comp (fun j=>D i j*z j)
  have hD' : ∀ f : Fin r→Coord r k,(Matrix.of (fun i j=>D' i (f j)) :
      Matrix (Fin r) (Fin r) ℤ).det.natAbs≤Δ := fun f =>hD (e∘f)
  have hx' : D'.map (Int.castRingHom ℝ) *ᵥ (fun i=>x (e i))=(fun i=>(y i:ℝ)) := by
    funext i
    rw [← congrFun hx i]
    change (∑ j,(D i (e j):ℝ)*x (e j))=∑ j,(D i j:ℝ)*x j
    exact e.sum_comp (fun j=>(D i j:ℝ)*x j)
  obtain ⟨z',hz',hDz'⟩ := own_lattice_positive_box_sum_coordinates D' hsurj' Δ hΔ hD' y
    (fun i=>cap (e i)) (fun i=>x (e i)) hx' (fun i=>hpos (e i)) m hm
  let z := fun i=>z' (e.symm i)
  refine ⟨z,fun i=>by simpa [z] using hz' (e.symm i),?_⟩
  funext i
  rw [← congrFun hDz' i]
  change (∑ j,D i j*z' (e.symm j))=∑ j,D i (e j)*z' j
  calc
    _ = ∑ j,D i (e j)*z' (e.symm (e j)) := (e.sum_comp (fun j=>D i j*z' (e.symm j))).symm
    _ = _ := by simp

/-- Actual categorical box conductor when the original integral matrix uses
coordinates in the common marginal image lattice. Equality of its intrinsic
coordinates therefore implies equality of every literal dependent marginal. -/
theorem actual_categorical_own_lattice_positive_box {I C : Type*} [Fintype I]
    {A : C→Type*} [∀ c,DecidableEq (A c)] (lab : ∀ c,I→A c)
    (D : Matrix (Fin r) I ℤ) (hcard : Fintype.card I=r+k)
    (hsurj : Function.Surjective D.mulVec) (Δ : ℕ) (hΔ : 1≤Δ)
    (hD : ∀ f : Fin r→I,(Matrix.of (fun i j=>D i (f j)) : Matrix (Fin r) (Fin r) ℤ).det.natAbs≤Δ)
    (howner : ∀ z w : I→ℤ,D *ᵥ z=D *ᵥ w→∀ c v,marginal (lab c) z v=marginal (lab c) w v)
    (z₀ cap : I→ℤ) (x : I→ℝ)
    (hx : D.map (Int.castRingHom ℝ) *ᵥ x=(fun i=>((D *ᵥ z₀) i:ℝ)))
    (hpos : ∀ i,0<x i ∧ x i<(cap i:ℝ)) (m : ℤ) (hm : positiveConductor Δ≤m) :
    ∃ z : I→ℤ, (∀ i,0≤z i ∧ z i≤m*cap i) ∧
      ∀ c v,marginal (lab c) z v=m*marginal (lab c) z₀ v := by
  obtain ⟨z,hz,hDz⟩ := own_lattice_positive_box_conductor D hcard hsurj Δ hΔ hD
    (D *ᵥ z₀) cap x hx hpos m hm
  refine ⟨z,hz,fun c v=>?_⟩
  have H : D *ᵥ z=D *ᵥ (m • z₀) := by rw [mulVec_smul,hDz]
  rw [howner z (m • z₀) H c v]
  unfold marginal
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : lab c i=v <;> simp [h]

#print axioms own_lattice_split_matrix
#print axioms kernel_rows_intrinsic_generation
#print axioms kernel_rows_annihilate
#print axioms real_kernel_chart_representation
#print axioms complementary_minor_exact
#print axioms kernel_complementary_full_minor_bound
#print axioms own_lattice_positive_box_sum_coordinates
#print axioms own_lattice_positive_box_conductor
#print axioms actual_categorical_own_lattice_positive_box
end D5.S3.Combinatorics.Probability.CategoricalOwnLatticeKernel
