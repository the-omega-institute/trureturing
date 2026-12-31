/- GID: D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareyAllCapConductor
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalScale/CategoricalFareyAllCapConductor
   mirror-E: none(waiver:all-determinant-farey-positive-box)
   anchors: []
   utility: none
   digest: Universal positive own-lattice box sufficiency for all positive determinant caps at all Farey pair scales. -/
import D5.S3.Combinatorics.Probability.CategoricalFareyBridgeConductor
import D5.S3.Combinatorics.Probability.CategoricalFareyOneDim
import D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalFareySixSliceAttachment
import D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalFareySmallTerminalArithmetic
import D5.S3.Combinatorics.Probability.CategoricalFareyStrictCoin
set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalFareyAllCapConductor
open scoped BigOperators
open Matrix
variable {I : Type*}
open D5.S3.Combinatorics.Probability.CategoricalPrimitiveFacetDescent
open D5.S3.Combinatorics.Probability.CategoricalSimplexHeightConductor
open D5.S3.Combinatorics.Probability.CategoricalNormalizedCoinConductor
open D5.S3.Combinatorics.Probability.CategoricalVertexDenominator
open D5.S3.Combinatorics.Probability.CategoricalFareyResidueConductor
open D5.S3.Combinatorics.Probability.CategoricalLargeDeterminantConductor
open D5.S3.Combinatorics.Probability.CategoricalPrimitiveRowCompletion
open D5.S3.Combinatorics.Probability.CategoricalStripeVertexGeometry
open D5.S3.Combinatorics.Probability.CategoricalFareyTerminalConductor
open D5.S3.Combinatorics.Probability.CategoricalFareyBridgeConductor
open D5.S3.Combinatorics.Probability.CategoricalFareyOneDim
open D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalFareySmallVertexEnvelope
open D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalFareySixSliceAttachment
open D5.S3.Combinatorics.Probability.CategoricalFareySmallScale
open D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalFareySmallTerminalArithmetic
open D5.S3.Combinatorics.Probability.CategoricalFareyStrictCoin

/-- Small determinant terminal simplex with actual bounded integral lifted rays,
where the heights meet the improved active-row envelope. All gcd branches are handled by the sharp residue mechanisms. -/
theorem farey_small_terminal_ray_grid {I : Type*} {k : ℕ}
    (g : I→Fin k→ℤ) (l : I→ℤ) (R : Fin (k+1)→Fin (k+1)→ℤ)
    (hR : ∀ i,StripeGrid g l (R i 0) (Fin.tail (R i)))
    (d : Fin (k+1)→ℕ) (hd : ∀ i,R i 0=(d i:ℤ))
    (B m : ℕ) (hB : 8≤B) (hB' : B≤35) (_hm : 0<m)
    (hp : ∀ i,0<d i) (hD : ∀ i,d i≤B) (hDen : ∀ i,d i≤smallDenCap B k)
    (hk : 2≤k) (hdim : 2^k≤B) (hf : FareyPairScale B m) (hLower : smallThreshold B≤m)
    (hdet : (Matrix.of (fun a i=>R i a) : Matrix (Fin (k+1)) (Fin (k+1)) ℤ).det≠0) :
    ∃ q : Fin k→ℤ,StripeGrid g l (m:ℤ) q := by
  classical
  by_cases hPair : ∃ i j, (d i).Coprime (d j)
  · obtain ⟨i,j,hco⟩ := hPair
    exact stripe_grid_of_coprime_ray_pair g l R hR d hd B m hp hD hf i j hco
  obtain ⟨h,W,hh,w,hw,hg,hcap⟩ := normalize_bounded_denominators d (smallDenCap B k) hp hDen
  have hpos (i : Fin (k+1)) : 0<w i := (hw i).1
  have hW (i : Fin (k+1)) : w i≤W := (hw i).2.2
  have hWp : 0<W := (hpos 0).trans_le (hW 0)
  have hHeight (i : Fin (k+1)) : R i 0=(h:ℤ)*(w i:ℤ) := by
    rw [hd, (hw i).2.1]
    push_cast
    rfl
  have hBounds := small_terminal_arithmetic B k h W m hB hB' hk hdim hh hWp hcap hLower
  have hSum : (∑ i,R i 0)≤(k+1:ℤ)*(h:ℤ)*(W:ℤ) := by
    have H : (∑ i : Fin (k+1), R i 0)≤∑ _i : Fin (k+1),(h:ℤ)*(W:ℤ) :=
      Finset.sum_le_sum fun i _=>by
        rw [hHeight]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hW i) (by positivity)
    simpa [mul_assoc] using H
  by_cases hh1 : h=1
  · have hwD (i : Fin (k+1)) : d i=w i := by simpa [hh1] using (hw i).2.1
    have hNotCo (i j : Fin (k+1)) : 2≤Nat.gcd (w i) (w j) := by
      have H : ¬(w i).Coprime (w j) := fun H=>hPair ⟨i,j,by simpa [hwD] using H⟩
      have Hpos : 0<Nat.gcd (w i) (w j) := Nat.gcd_pos_of_pos_left _ (hpos i)
      rw [Nat.coprime_iff_gcd_eq_one] at H
      omega
    have hThreshold : W*W/2-W≤m := hBounds.1 hh1
    exact strict_no_coprime_pair_simplex_grid g l R hR w hpos hg hNotCo
      (fun i=>by rw [←hwD]; exact hd i) W m hW hThreshold
  · by_cases hh2 : h=2
    · have hThreshold : (∑ i,R i 0)/2+2*((W:ℤ)-1)*((W:ℤ)-2)-1≤m := by
        have H : (∑ i,R i 0)/2≤((k+1:ℤ)*(h:ℤ)*(W:ℤ))/2 := Int.ediv_le_ediv (by omega) hSum
        linarith [hBounds.2.1 hh2]
      exact even_height_simplex_grid g l R hR w hpos hg (fun i=>by simpa [hh2] using hHeight i)
        hdet W hW m hThreshold
    · have h3 : 3≤h := by omega
      have hThreshold : (∑ i,R i 0)+(h:ℤ)*((((W:ℤ)-1)*((W:ℤ)-2))-1)≤m := by
        linarith [hBounds.2.2 h3]
      exact stripe_grid_simplex_height_bound_of_det g l R hR (h:ℤ)
        (((W:ℤ)-1)*((W:ℤ)-2)) m (by exact_mod_cast hh)
        (fun i=>by rw [hHeight]; exact mul_pos (by exact_mod_cast hh) (by exact_mod_cast hpos i))
        (fun i=>⟨w i,hHeight i⟩) hdet
        (normalized_integer_coin_conductor w hpos hg W hW h (by exact_mod_cast hh) (fun i=>R i 0) hHeight)
        hThreshold

/-- All positive determinant caps and all dimensions: the actual
Farey pair condition supplies an integral original-stripe point.
The small range uses an exact one-dimensional grid theorem, retained
nonprimitive vertex envelopes, checked terminal arithmetic, and the
special actual determinant-six scale-ten polygon slice. -/
theorem farey_all_dimension_stripe [Fintype I] (n B m : ℕ)
    (hB : 1≤B) (hm : 0<m) (hf : FareyPairScale B m) :
    ∀ (g : I→Fin n→ℤ) (l : I→ℤ),
      (∀ v : Fin n→ℤ,∃ w : I→ℤ,∀ j,(∑ i,w i*g i j)=v j) →
      (∀ f : Fin n→I,(Matrix.of (fun i j=>g (f i) j):Matrix (Fin n) (Fin n) ℤ).det.natAbs≤B) →
      ∀ x : Fin n→ℝ,StrictStripe g l x → ∃ q : Fin n→ℤ,StripeGrid g l (m:ℤ) q := by
  by_cases hLarge : 36≤B
  · exact farey_all_dimension_stripe_from_36 n B m hLarge hm hf
  have hSmall : B≤35 := by omega
  induction n with
  | zero =>
    intro g l hspan hD x hx
    exact zero_dimension_stripe_grid g l x hx.1 m (by positivity)
  | succ k ih =>
    intro g l hspan hD x hx
    by_cases hk : k=0
    · subst k
      exact farey_one_dim_stripe g l B m hm hspan hD x hx hf
    rcases primitive_facet_or_retained_nonprimitive g l x hx with H|H
    · obtain ⟨i,hi,b,v,hv,O,hO,hvO,hrel⟩ := H
      obtain ⟨T,hspan',hD',⟨x',hx'⟩,hLift⟩ :=
        primitive_relative_facet_descent g l B hspan hD i hi b v hv O hO hvO hrel
      obtain ⟨q,hq⟩ := ih (projected g T) (restrictedLower g T l b) hspan' hD' x' hx'
      exact ⟨liftGrid T m b q,hLift m q hq⟩
    · obtain ⟨S,hEq,hRows⟩ := H
      obtain ⟨hpow,v,hv,d,q,hq⟩ :=
        retained_nonprimitive_vertex_envelope g l S hEq hRows B hspan hD x hx
      have hB4 : 4≤B := by
        have H := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤k+1 by omega)
        exact H.trans hpow
      rcases small_farey_scale_lower B m hB4 hSmall hm hf with H|hLower
      · have hk1 : k=1 := by
          by_contra! H'
          have Hpow := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤k+1 by omega)
          have HB := H.1
          norm_num at Hpow
          omega
        subst k
        rcases H with ⟨rfl,rfl⟩
        exact six_retained_terminal_grid g l S hEq hRows hspan hD x hx
      · let R := fun i=>(Fin.cons (d i:ℤ) (q i):Fin (k+2)→ℤ)
        have hR (i : Fin (k+2)) : StripeGrid g l (R i 0) (Fin.tail (R i)) := by
          simpa [R] using (hq i).2.2.2.2.2.2.2
        have hRdet : (Matrix.of (fun a i=>R i a):Matrix (Fin (k+2)) (Fin (k+2)) ℤ).det≠0 :=
          lifted_ray_det_ne_zero v d q (fun i=>(hq i).1)
            (fun i=>(hq i).2.2.2.2.2.2.1) (augmented_det_of_affineIndependent v hv)
        by_cases hTiny : B≤7
        · have hk1 : k=1 := by
            by_contra! H'
            have Hpow := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤k+1 by omega)
            norm_num at Hpow
            omega
          subst k
          have htwo : ∀ i,d i=2∨d i=6 := fun i=>(hq i).2.2.2.2.2.1 rfl hTiny
          have hM : 12≤m∨((∀ i,d i=2) ∧ 2≤m) := by
            by_cases h5 : B≤5
            · right
              refine ⟨fun i=>(hq i).2.2.2.2.1 rfl h5,?_⟩
              interval_cases B <;> norm_num [smallThreshold] at hLower <;> omega
            · left
              interval_cases B <;> norm_num [smallThreshold] at hLower <;> omega
          exact tiny_two_dim_ray_grid g l R hR d (fun _=>rfl) htwo m hM hRdet
        · have hDen (i : Fin (k+2)) : d i≤smallDenCap B (k+1) := by
            unfold smallDenCap
            split
            · rename_i H'
              exact (hq i).2.2.2.1 H'.1 (by omega)
            · split
              · rename_i H'
                have H'' := (hq i).2.2.1 H'.1 H'.2
                omega
              · exact (hq i).2.1
          exact farey_small_terminal_ray_grid g l R hR d (fun _=>rfl) B m
            (by omega) hSmall hm (fun i=>(hq i).1) (fun i=>(hq i).2.1) hDen
            (by omega) hpow hf hLower hRdet

open D5.S3.Combinatorics.Probability.CategoricalOwnLatticeKernel
open D5.S3.Combinatorics.Probability.CategoricalPositiveBoxConductor
open D5.S3.Combinatorics.Probability.FixedAlphabetMarkov
variable {r k : ℕ}
theorem farey_positive_box_grid [Fintype I]
    (g : I→Fin k→ℤ) (z₀ U : I→ℤ) (D : ℕ) (hD1 : 1≤D)
    (hspan : ∀ v : Fin k→ℤ,∃ w : I→ℤ,∀ j,(∑ i,w i*g i j)=v j)
    (hD : ∀ f : Fin k→I,(Matrix.of (fun i j => g (f i) j) :
      Matrix (Fin k) (Fin k) ℤ).det.natAbs≤D)
    (x : Fin k→ℝ) (hx : StrictBox g z₀ U x) (m : ℕ) (hm : 0<m) (hf : FareyPairScale D m) :
    ∃ q : Fin k→ℤ, ∀ i,0≤actualGridTable g z₀ (m:ℤ) q i ∧
      actualGridTable g z₀ m q i≤(m:ℤ)*U i := by
  obtain ⟨l,t,ht,hlo,hhi⟩ := strict_box_contains_integer_stripe g z₀ U x hx
  obtain ⟨q,hq⟩ := farey_all_dimension_stripe k D m hD1 hm hf g l hspan hD t ht
  have hm0 : (0:ℤ)≤(m:ℤ) := by positivity
  refine ⟨q,fun i=>?_⟩
  have H := hq i
  unfold actualGridTable
  constructor
  · nlinarith [mul_nonneg hm0 (hlo i),H.1]
  · nlinarith [mul_le_mul_of_nonneg_left (hhi i) hm0,H.2]


theorem farey_own_lattice_sum_coordinates
    (D : Matrix (Fin r) (Coord r k) ℤ) (hsurj : Function.Surjective D.mulVec)
    (Δ : ℕ) (hΔ : 1≤Δ)
    (hD : ∀ f : Fin r→Coord r k,(Matrix.of (fun i j => D i (f j)) :
      Matrix (Fin r) (Fin r) ℤ).det.natAbs≤Δ)
    (y : Fin r→ℤ) (cap : Coord r k→ℤ) (x : Coord r k→ℝ)
    (hx : D.map (Int.castRingHom ℝ) *ᵥ x=(fun i=>(y i:ℝ)))
    (hpos : ∀ i,0<x i ∧ x i<(cap i:ℝ)) (m : ℕ) (hm : 0<m) (hf : FareyPairScale Δ m) :
    ∃ z : Coord r k→ℤ, (∀ i,0≤z i ∧ z i≤(m:ℤ)*cap i) ∧ D *ᵥ z=(m:ℤ) • y := by
  obtain ⟨U,S,hUS,hSU,hDU⟩ := own_lattice_split_matrix D hsurj
  obtain ⟨z₀,hz⟩ := hsurj y
  obtain ⟨t,ht⟩ := real_kernel_chart_representation D U S hUS hDU y z₀ hz x hx
  have hbox : StrictBox (kernelRows U) z₀ cap t := by
    intro i; rw [← ht i]; exact hpos i
  obtain ⟨q,hq⟩ := farey_positive_box_grid (kernelRows U) z₀ cap Δ hΔ
    (kernel_rows_intrinsic_generation U S hSU)
    (kernel_complementary_full_minor_bound D U S hUS hDU Δ hD) t hbox m hm hf
  let z := actualGridTable (kernelRows U) z₀ m q
  refine ⟨z,hq,?_⟩
  have hZ : z=(m:ℤ) • z₀+(Matrix.of (kernelRows U) : Matrix (Coord r k) (Fin k) ℤ)*ᵥ q := by
    funext i; rfl
  rw [hZ,mulVec_add,mulVec_smul,hz,mulVec_mulVec,kernel_rows_annihilate D U hDU,
    zero_mulVec,add_zero]

/-- Complete positive own-lattice box conductor for arbitrary finite column
index type of cardinality rank plus nullity. This is the actual original
integer matrix upper theorem, not a merely assumed kernel-chart theorem. -/
theorem farey_own_lattice_box {I : Type*} [Fintype I]
    (D : Matrix (Fin r) I ℤ) (hcard : Fintype.card I=r+k)
    (hsurj : Function.Surjective D.mulVec) (Δ : ℕ) (hΔ : 1≤Δ)
    (hD : ∀ f : Fin r→I,(Matrix.of (fun i j => D i (f j)) : Matrix (Fin r) (Fin r) ℤ).det.natAbs≤Δ)
    (y : Fin r→ℤ) (cap : I→ℤ) (x : I→ℝ)
    (hx : D.map (Int.castRingHom ℝ) *ᵥ x=(fun i=>(y i:ℝ)))
    (hpos : ∀ i,0<x i ∧ x i<(cap i:ℝ)) (m : ℕ) (hm : 0<m) (hf : FareyPairScale Δ m) :
    ∃ z : I→ℤ, (∀ i,0≤z i ∧ z i≤(m:ℤ)*cap i) ∧ D *ᵥ z=(m:ℤ) • y := by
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
  obtain ⟨z',hz',hDz'⟩ := farey_own_lattice_sum_coordinates D' hsurj' Δ hΔ hD' y
    (fun i=>cap (e i)) (fun i=>x (e i)) hx' (fun i=>hpos (e i)) m hm hf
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
theorem actual_farey_categorical_box {I C : Type*} [Fintype I]
    {A : C→Type*} [∀ c,DecidableEq (A c)] (lab : ∀ c,I→A c)
    (D : Matrix (Fin r) I ℤ) (hcard : Fintype.card I=r+k)
    (hsurj : Function.Surjective D.mulVec) (Δ : ℕ) (hΔ : 1≤Δ)
    (hD : ∀ f : Fin r→I,(Matrix.of (fun i j=>D i (f j)) : Matrix (Fin r) (Fin r) ℤ).det.natAbs≤Δ)
    (howner : ∀ z w : I→ℤ,D *ᵥ z=D *ᵥ w→∀ c v,marginal (lab c) z v=marginal (lab c) w v)
    (z₀ cap : I→ℤ) (x : I→ℝ)
    (hx : D.map (Int.castRingHom ℝ) *ᵥ x=(fun i=>((D *ᵥ z₀) i:ℝ)))
    (hpos : ∀ i,0<x i ∧ x i<(cap i:ℝ)) (m : ℕ) (hm : 0<m) (hf : FareyPairScale Δ m) :
    ∃ z : I→ℤ, (∀ i,0≤z i ∧ z i≤(m:ℤ)*cap i) ∧
      ∀ c v,marginal (lab c) z v=(m:ℤ)*marginal (lab c) z₀ v := by
  obtain ⟨z,hz,hDz⟩ := farey_own_lattice_box D hcard hsurj Δ hΔ hD
    (D *ᵥ z₀) cap x hx hpos m hm hf
  refine ⟨z,hz,fun c v=>?_⟩
  have H : D *ᵥ z=D *ᵥ ((m:ℤ) • z₀) := by rw [mulVec_smul,hDz]
  rw [howner z ((m:ℤ) • z₀) H c v]
  unfold marginal
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : lab c i=v <;> simp [h]

#print axioms farey_small_terminal_ray_grid
#print axioms farey_all_dimension_stripe
#print axioms farey_positive_box_grid
#print axioms farey_own_lattice_sum_coordinates
#print axioms farey_own_lattice_box
#print axioms actual_farey_categorical_box
end D5.S3.Combinatorics.Probability.CategoricalScale.CategoricalFareyAllCapConductor
