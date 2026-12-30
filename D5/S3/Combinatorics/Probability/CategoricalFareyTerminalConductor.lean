/- GID: D5/S3/Combinatorics/Probability/CategoricalFareyTerminalConductor
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalFareyTerminalConductor
   mirror-E: none(waiver:large-determinant-farey-positive-box)
   anchors: []
   utility: none
   digest: Actual all-dimensional positive own-lattice box at universal Farey pair scales for determinant caps at least 201. -/
import D5.S3.Combinatorics.Probability.CategoricalOwnLatticeKernel
import D5.S3.Combinatorics.Probability.CategoricalLargeDeterminantConductor
import D5.S3.Combinatorics.Probability.CategoricalFareyResidueConductor
import D5.S3.Combinatorics.Probability.CategoricalFareyScaleLowerBound
set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalFareyTerminalConductor
open scoped BigOperators
open Matrix
variable {I : Type*}
open D5.S3.Combinatorics.Probability.CategoricalPrimitiveFacetDescent
open D5.S3.Combinatorics.Probability.CategoricalSimplexHeightConductor
open D5.S3.Combinatorics.Probability.CategoricalNormalizedCoinConductor
open D5.S3.Combinatorics.Probability.CategoricalVertexDenominator
open D5.S3.Combinatorics.Probability.CategoricalFareyResidueConductor
open D5.S3.Combinatorics.Probability.CategoricalFareyScaleLowerBound
open D5.S3.Combinatorics.Probability.CategoricalLargeDeterminantConductor
open D5.S3.Combinatorics.Probability.CategoricalPrimitiveRowCompletion
open D5.S3.Combinatorics.Probability.CategoricalStripeVertexGeometry

/-- Positive scale satisfying every determinant-one pair coin test up to
the determinant cap. This is the arithmetic form of the universal
Farey interval grid condition (including nonadjacent coprime pairs). -/
def FareyPairScale (B m : ℕ) : Prop :=
  ∀ a e : ℕ, 0<a → a≤B → 0<e → e≤B → a.Coprime e →
    ∃ u v : ℕ, a*u+e*v=m

theorem farey_pair_scale_large_lower (B m : ℕ) (hB : 201≤B) (hm : 0<m)
    (h : FareyPairScale B m) : 3*B*B<5*m := by
  apply eight_interval_scale_lower_bound B m hB hm
  intro i
  let a := B-i.val
  let e := a-1
  have ha : 0<a := by dsimp [a]; omega
  have he : 0<e := by dsimp [e,a]; omega
  have haB : a≤B := Nat.sub_le _ _
  have heB : e≤B := (Nat.sub_le _ _).trans haB
  have hco : a.Coprime e := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hadd : e+1=a := by dsimp [e]; omega
    rw [← hadd]
    simp
  obtain ⟨u,v,huv⟩ := h a e ha haB he heB hco
  refine ⟨u+v,?_,?_⟩
  have hE : e=B-(i.val+1) := Nat.sub_sub _ _ _
  · rw [←hE]
    calc
      e*(u+v)=e*u+e*v := by ring
      _≤a*u+e*v := Nat.add_le_add_right (Nat.mul_le_mul_right u (Nat.sub_le _ _)) _
      _=m := huv
  · calc
      m=a*u+e*v := huv.symm
      _≤a*u+a*v := Nat.add_le_add_left (Nat.mul_le_mul_right v (Nat.sub_le _ _)) _
      _=a*(u+v) := by ring

/-- A pair of actual lifted rays whose heights meet the coprime coin
criterion supplies an actual grid point in the stripe. -/
theorem stripe_grid_of_coprime_ray_pair {I : Type*} {k : ℕ}
    (g : I→Fin k→ℤ) (l : I→ℤ) (R : Fin (k+1)→Fin (k+1)→ℤ)
    (hR : ∀ i,StripeGrid g l (R i 0) (Fin.tail (R i)))
    (d : Fin (k+1)→ℕ) (hd : ∀ i,R i 0=(d i:ℤ))
    (B m : ℕ) (hp : ∀ i,0<d i) (hD : ∀ i,d i≤B)
    (hf : FareyPairScale B m) (i j : Fin (k+1)) (hc : (d i).Coprime (d j)) :
    ∃ q : Fin k→ℤ,StripeGrid g l (m:ℤ) q := by
  classical
  obtain ⟨u,v,huv⟩ := hf (d i) (d j) (hp i) (hD i) (hp j) (hD j) hc
  let p : Fin (k+1)→ℤ := fun a=>(u:ℤ)*R i a+(v:ℤ)*R j a
  let β : Fin (k+1)→ℝ := fun a=>(if a=i then (u:ℝ) else 0)+(if a=j then (v:ℝ) else 0)
  have h0 : p 0=(m:ℤ) := by
    simp only [p,hd]
    exact_mod_cast (show u*d i+v*d j=m by simpa [mul_comm] using huv)
  have hβ (a : Fin (k+1)) : 0≤β a := by
    unfold β
    positivity
  have hrep (a : Fin (k+1)) : (p a:ℝ)=∑ b,β b*(R b a:ℝ) := by
    simp only [β,p,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    simp_rw [add_mul,ite_mul,zero_mul]
    rw [Finset.sum_add_distrib]
    simp
  exact ⟨Fin.tail p,h0 ▸ stripe_grid_of_ray_combination g l R hR p β hβ hrep⟩

/-- Large determinant terminal simplex, with actual integral lifted rays,
where the number of vertices satisfies the explicit cutoff dimension
bound. All gcd branches are handled by the sharp residue mechanisms. -/
theorem farey_large_terminal_ray_grid {I : Type*} {k : ℕ}
    (g : I→Fin k→ℤ) (l : I→ℤ) (R : Fin (k+1)→Fin (k+1)→ℤ)
    (hR : ∀ i,StripeGrid g l (R i 0) (Fin.tail (R i)))
    (d : Fin (k+1)→ℕ) (hd : ∀ i,R i 0=(d i:ℤ))
    (B m : ℕ) (hB : 201≤B) (hm : 0<m)
    (hp : ∀ i,0<d i) (hD : ∀ i,d i≤B)
    (hdim : 20*(k+1)≤B) (hf : FareyPairScale B m)
    (hdet : (Matrix.of (fun a i=>R i a) : Matrix (Fin (k+1)) (Fin (k+1)) ℤ).det≠0) :
    ∃ q : Fin k→ℤ,StripeGrid g l (m:ℤ) q := by
  classical
  by_cases hPair : ∃ i j, (d i).Coprime (d j)
  · obtain ⟨i,j,hco⟩ := hPair
    exact stripe_grid_of_coprime_ray_pair g l R hR d hd B m hp hD hf i j hco
  obtain ⟨h,W,hh,w,hw,hg,hcap⟩ := normalize_bounded_denominators d B hp hD
  have hpos (i : Fin (k+1)) : 0<w i := (hw i).1
  have hW (i : Fin (k+1)) : w i≤W := (hw i).2.2
  have hWp : 0<W := (hpos 0).trans_le (hW 0)
  have hWb : W≤B := by
    have H := Nat.mul_le_mul_right W (show 1≤h by omega)
    simp at H
    exact H.trans hcap
  have hHeight (i : Fin (k+1)) : R i 0=(h:ℤ)*(w i:ℤ) := by
    rw [hd, (hw i).2.1]
    push_cast
    rfl
  have hLarge := farey_pair_scale_large_lower B m hB hm hf
  have hSum : (∑ i,R i 0)≤(k+1:ℕ)*(B:ℤ) := by
    have H : (∑ i : Fin (k+1), R i 0)≤∑ _i : Fin (k+1),(B:ℤ) :=
      Finset.sum_le_sum fun i _=>by rw [hd]; exact_mod_cast hD i
    simpa using H
  have hSum20 : 20*(∑ i,R i 0)≤(B:ℤ)*B := by
    have H := mul_le_mul_of_nonneg_left hSum (show (0:ℤ)≤20 by omega)
    have H' : 20*(k+1:ℕ)≤(B:ℤ) := by exact_mod_cast hdim
    have H'' := mul_le_mul_of_nonneg_right H' (show (0:ℤ)≤B by positivity)
    nlinarith
  by_cases hh1 : h=1
  · have hwD (i : Fin (k+1)) : d i=w i := by simpa [hh1] using (hw i).2.1
    have hNotCo (i j : Fin (k+1)) : 2≤Nat.gcd (w i) (w j) := by
      have H : ¬(w i).Coprime (w j) := fun H=>hPair ⟨i,j,by simpa [hwD] using H⟩
      have Hpos : 0<Nat.gcd (w i) (w j) := Nat.gcd_pos_of_pos_left _ (hpos i)
      rw [Nat.coprime_iff_gcd_eq_one] at H
      omega
    have hThreshold : W*W/2-W+1≤m := by
      have H := Nat.mul_le_mul hWb hWb
      have H0 := Nat.div_mul_le_self (W*W) 2
      have H1 : W*W/2≤m := by nlinarith
      omega
    exact no_coprime_pair_simplex_grid g l R hR w hpos hg hNotCo
      (fun i=>by rw [←hwD]; exact hd i) W m hW hThreshold
  · by_cases hh2 : h=2
    · have hW2 : 2*W≤B := by simpa [hh2] using hcap
      have hThreshold : (∑ i,R i 0)/2+2*((W:ℤ)-1)*((W:ℤ)-2)-1≤m := by
        have H : (2:ℤ)*W≤B := by exact_mod_cast hW2
        have HB0 : 0≤(B:ℤ) := by positivity
        have HW0 : 0≤(W:ℤ) := by positivity
        have Hsq := mul_le_mul H H (by positivity : 0≤(2:ℤ)*W) HB0
        have HLarge : (3:ℤ)*B*B<5*(m:ℤ) := by exact_mod_cast hLarge
        have Hdiv := Int.ediv_mul_le (∑ i,R i 0) (by omega : (2:ℤ)≠0)
        have hWp' : (1:ℤ)≤W := by exact_mod_cast hWp
        nlinarith
      exact even_height_simplex_grid g l R hR w hpos hg (fun i=>by simpa [hh2] using hHeight i)
        hdet W hW m hThreshold
    · have h3 : 3≤h := by omega
      have hThreshold : (∑ i,R i 0)+(h:ℤ)*((((W:ℤ)-1)*((W:ℤ)-2))-1)≤m := by
        have Hh : (3:ℤ)≤h := by exact_mod_cast h3
        have Hhp : (h:ℤ)*(W:ℤ)≤B := by exact_mod_cast hcap
        have HB0 : 0≤(B:ℤ) := by positivity
        have HW0 : 0≤(W:ℤ) := by positivity
        have Hsq := mul_le_mul Hhp Hhp (by positivity : 0≤(h:ℤ)*W) HB0
        have Hk : 3*((h:ℤ)*W*W)≤(h:ℤ)*W*((h:ℤ)*W) := by
          have HX := mul_le_mul_of_nonneg_right Hh (show 0≤(h:ℤ)*W*W by positivity)
          nlinarith
        have HLarge : (3:ℤ)*B*B<5*(m:ℤ) := by exact_mod_cast hLarge
        have hWp' : (1:ℤ)≤W := by exact_mod_cast hWp
        have Hupper : (h:ℤ)*((((W:ℤ)-1)*((W:ℤ)-2))-1)≤(h:ℤ)*W*W := by
          have H := mul_le_mul_of_nonneg_left (show (((W:ℤ)-1)*((W:ℤ)-2))-1 ≤ (W:ℤ)*W by nlinarith)
            (show 0≤(h:ℤ) by positivity)
          nlinarith
        nlinarith
      exact stripe_grid_simplex_height_bound_of_det g l R hR (h:ℤ)
        (((W:ℤ)-1)*((W:ℤ)-2)) m (by exact_mod_cast hh)
        (fun i=>by rw [hHeight]; exact mul_pos (by exact_mod_cast hh) (by exact_mod_cast hpos i))
        (fun i=>⟨w i,hHeight i⟩) hdet
        (normalized_integer_coin_conductor w hpos hg W hW h (by exact_mod_cast hh) (fun i=>R i 0) hHeight)
        hThreshold

/-- Intrinsic real stripe data supplies a complete active integer simplex,
and the actual Farey pair condition then produces the terminal grid. -/
theorem farey_large_terminal_stripe [Fintype I] {k : ℕ}
    (g : I→Fin k→ℤ) (l : I→ℤ) (B m : ℕ) (hB : 201≤B) (hm : 0<m)
    (hspan : ∀ v : Fin k→ℤ, ∃ w : I→ℤ, ∀ j,(∑ i,w i*g i j)=v j)
    (hD : ∀ f : Fin k→I,(Matrix.of (fun i j=>g (f i) j):Matrix (Fin k) (Fin k) ℤ).det.natAbs≤B)
    (x : Fin k→ℝ) (hx : StrictStripe g l x) (hdim : 20*(k+1)≤B)
    (hf : FareyPairScale B m) :
    ∃ q : Fin k→ℤ,StripeGrid g l (m:ℤ) q := by
  classical
  obtain ⟨v,hv,hs,f,b,hdet,hsol⟩ := stripe_active_vertex_simplex g l
    (stripeSet_compact_of_intrinsic_rows g l hspan) x hx
  have H := fun i=>active_stripe_vertex_denominator g l B hD (v i) (hs i)
    (f i) (b i) (hdet i) (hsol i)
  choose d hd hD' q hq hgrid using H
  let R := fun i=>(Fin.cons (d i:ℤ) (q i):Fin (k+1)→ℤ)
  have hR (i : Fin (k+1)) : StripeGrid g l (R i 0) (Fin.tail (R i)) := by
    simpa [R] using hgrid i
  have hRdet : (Matrix.of (fun a i=>R i a) : Matrix (Fin (k+1)) (Fin (k+1)) ℤ).det≠0 :=
    lifted_ray_det_ne_zero v d q hd hq (augmented_det_of_affineIndependent v hv)
  exact farey_large_terminal_ray_grid g l R hR d (fun _=>rfl) B m hB hm hd hD' hdim hf hRdet

private theorem large_pow_dimension_twenty (n B : ℕ) (hB : 201≤B) (hpow : 2^n≤B) :
    20*(n+1)≤B := by
  by_cases h : n≤7
  · omega
  · have h8 : 8≤n := by omega
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h8
    have H (j : ℕ) : 20*((8+j)+1)≤2^(8+j) := by
      induction j with
      | zero => decide
      | succ j ih =>
        rw [show 8+(j+1)=8+j+1 by omega,pow_succ]
        omega
    exact (H a).trans hpow

/-- All-dimensional intrinsic integer stripe theorem for the analytic
large-determinant range, by actual primitive relative-facet descent. -/
theorem farey_large_all_dimension_stripe [Fintype I] (n B m : ℕ)
    (hB : 201≤B) (hm : 0<m) (hf : FareyPairScale B m) :
    ∀ (g : I→Fin n→ℤ) (l : I→ℤ),
      (∀ v : Fin n→ℤ,∃ w : I→ℤ,∀ j,(∑ i,w i*g i j)=v j) →
      (∀ f : Fin n→I,(Matrix.of (fun i j=>g (f i) j):Matrix (Fin n) (Fin n) ℤ).det.natAbs≤B) →
      ∀ x : Fin n→ℝ,StrictStripe g l x → ∃ q : Fin n→ℤ, StripeGrid g l (m:ℤ) q := by
  induction n with
  | zero =>
    intro g l hspan hD x hx
    exact zero_dimension_stripe_grid g l x hx.1 m (by positivity)
  | succ k ih =>
    intro g l hspan hD x hx
    by_cases H : 20*(k+1+1)≤B
    · exact farey_large_terminal_stripe g l B m hB hm hspan hD x hx H hf
    · rcases primitive_facet_or_terminal_dimension g l B hspan hD x hx with H'|H'
      · obtain ⟨i,hi,b,v,hv,O,hO,hvO,hrel⟩ := H'
        obtain ⟨T,hspan',hD',⟨x',hx'⟩,hLift⟩ :=
          primitive_relative_facet_descent g l B hspan hD i hi b v hv O hO hvO hrel
        obtain ⟨q,hq⟩ := ih (projected g T) (restrictedLower g T l b) hspan' hD' x' hx'
        exact ⟨liftGrid T m b q,hLift m q hq⟩
      · exact False.elim (H (large_pow_dimension_twenty (k+1) B hB H'))

#print axioms farey_large_all_dimension_stripe
#print axioms farey_large_terminal_stripe
#print axioms farey_large_terminal_ray_grid
#print axioms farey_pair_scale_large_lower
#print axioms stripe_grid_of_coprime_ray_pair
open D5.S3.Combinatorics.Probability.CategoricalOwnLatticeKernel
open D5.S3.Combinatorics.Probability.CategoricalPositiveBoxConductor
open D5.S3.Combinatorics.Probability.FixedAlphabetMarkov
variable {r k : ℕ}
theorem farey_large_positive_box_grid [Fintype I]
    (g : I→Fin k→ℤ) (z₀ U : I→ℤ) (D : ℕ) (hD1 : 201≤D)
    (hspan : ∀ v : Fin k→ℤ,∃ w : I→ℤ,∀ j,(∑ i,w i*g i j)=v j)
    (hD : ∀ f : Fin k→I,(Matrix.of (fun i j => g (f i) j) :
      Matrix (Fin k) (Fin k) ℤ).det.natAbs≤D)
    (x : Fin k→ℝ) (hx : StrictBox g z₀ U x) (m : ℕ) (hm : 0<m) (hf : FareyPairScale D m) :
    ∃ q : Fin k→ℤ, ∀ i,0≤actualGridTable g z₀ (m:ℤ) q i ∧
      actualGridTable g z₀ m q i≤(m:ℤ)*U i := by
  obtain ⟨l,t,ht,hlo,hhi⟩ := strict_box_contains_integer_stripe g z₀ U x hx
  obtain ⟨q,hq⟩ := farey_large_all_dimension_stripe k D m hD1 hm hf g l hspan hD t ht
  have hm0 : (0:ℤ)≤(m:ℤ) := by positivity
  refine ⟨q,fun i=>?_⟩
  have H := hq i
  unfold actualGridTable
  constructor
  · nlinarith [mul_nonneg hm0 (hlo i),H.1]
  · nlinarith [mul_le_mul_of_nonneg_left (hhi i) hm0,H.2]


theorem farey_large_own_lattice_sum_coordinates
    (D : Matrix (Fin r) (Coord r k) ℤ) (hsurj : Function.Surjective D.mulVec)
    (Δ : ℕ) (hΔ : 201≤Δ)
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
  obtain ⟨q,hq⟩ := farey_large_positive_box_grid (kernelRows U) z₀ cap Δ hΔ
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
theorem farey_large_own_lattice_box {I : Type*} [Fintype I]
    (D : Matrix (Fin r) I ℤ) (hcard : Fintype.card I=r+k)
    (hsurj : Function.Surjective D.mulVec) (Δ : ℕ) (hΔ : 201≤Δ)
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
  obtain ⟨z',hz',hDz'⟩ := farey_large_own_lattice_sum_coordinates D' hsurj' Δ hΔ hD' y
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
theorem actual_farey_large_categorical_box {I C : Type*} [Fintype I]
    {A : C→Type*} [∀ c,DecidableEq (A c)] (lab : ∀ c,I→A c)
    (D : Matrix (Fin r) I ℤ) (hcard : Fintype.card I=r+k)
    (hsurj : Function.Surjective D.mulVec) (Δ : ℕ) (hΔ : 201≤Δ)
    (hD : ∀ f : Fin r→I,(Matrix.of (fun i j=>D i (f j)) : Matrix (Fin r) (Fin r) ℤ).det.natAbs≤Δ)
    (howner : ∀ z w : I→ℤ,D *ᵥ z=D *ᵥ w→∀ c v,marginal (lab c) z v=marginal (lab c) w v)
    (z₀ cap : I→ℤ) (x : I→ℝ)
    (hx : D.map (Int.castRingHom ℝ) *ᵥ x=(fun i=>((D *ᵥ z₀) i:ℝ)))
    (hpos : ∀ i,0<x i ∧ x i<(cap i:ℝ)) (m : ℕ) (hm : 0<m) (hf : FareyPairScale Δ m) :
    ∃ z : I→ℤ, (∀ i,0≤z i ∧ z i≤(m:ℤ)*cap i) ∧
      ∀ c v,marginal (lab c) z v=(m:ℤ)*marginal (lab c) z₀ v := by
  obtain ⟨z,hz,hDz⟩ := farey_large_own_lattice_box D hcard hsurj Δ hΔ hD
    (D *ᵥ z₀) cap x hx hpos m hm hf
  refine ⟨z,hz,fun c v=>?_⟩
  have H : D *ᵥ z=D *ᵥ ((m:ℤ) • z₀) := by rw [mulVec_smul,hDz]
  rw [howner z ((m:ℤ) • z₀) H c v]
  unfold marginal
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : lab c i=v <;> simp [h]

#print axioms farey_large_positive_box_grid
#print axioms farey_large_own_lattice_sum_coordinates
#print axioms farey_large_own_lattice_box
#print axioms actual_farey_large_categorical_box
end D5.S3.Combinatorics.Probability.CategoricalFareyTerminalConductor
