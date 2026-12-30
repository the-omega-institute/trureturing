/- GID: D5/S3/Combinatorics/Probability/CategoricalSmallDeterminantConductor
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalSmallDeterminantConductor
   mirror-E: none(waiver:small-determinant-stripe-conductor)
   anchors: []
   utility: none
   digest: Exact small determinant terminal chamber grid bounds and all-dimension conductor. -/
import D5.S3.Combinatorics.Probability.CategoricalLargeDeterminantConductor

set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalSmallDeterminantConductor
open scoped BigOperators
open Matrix Set
open D5.S3.Combinatorics.Probability.CategoricalPrimitiveFacetDescent
open D5.S3.Combinatorics.Probability.CategoricalVertexDenominator
open D5.S3.Combinatorics.Probability.CategoricalStripeVertexGeometry
open D5.S3.Combinatorics.Probability.CategoricalPrimitiveRowCompletion
open D5.S3.Combinatorics.Probability.CategoricalLargeDeterminantConductor
open D5.S3.Combinatorics.Probability.CategoricalSimplexHeightConductor
open D5.S3.Combinatorics.Probability.CategoricalNormalizedCoinConductor
open D5.S3.Combinatorics.Probability.FixedAlphabetMarkov

variable {I : Type*} {k : ℕ}

private theorem rational_in_open_unit (x : ℝ) (N q : ℤ) (d : ℕ)
    (hd : 0<d) (hq : (q:ℝ)=(d:ℝ)*x) (hx : (N:ℝ)<x ∧ x<(N:ℝ)+1) :
    0<q-(d:ℤ)*N ∧ q-(d:ℤ)*N<(d:ℤ) := by
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  have hL : (d:ℝ)*(N:ℝ)<q := by rw [hq]; exact mul_lt_mul_of_pos_left hx.1 hdR
  have hU : (q:ℝ)<(d:ℝ)*((N:ℝ)+1) := by rw [hq]; exact mul_lt_mul_of_pos_left hx.2 hdR
  constructor
  · have H : (0:ℝ)<(q:ℝ)-(d:ℝ)*(N:ℝ) := by linarith
    exact_mod_cast H
  · have H : (q:ℝ)-(d:ℝ)*(N:ℝ)<(d:ℝ) := by linarith
    exact_mod_cast H

private theorem rational_open_unit_two (x : ℝ) (N q : ℤ) (d : ℕ)
    (hd : 0<d) (hD : d≤2) (hq : (q:ℝ)=(d:ℝ)*x)
    (hx : (N:ℝ)<x ∧ x<(N:ℝ)+1) : x=(N:ℝ)+1/2 := by
  have H := rational_in_open_unit x N q d hd hq hx
  have hd2 : d=2 := by omega
  have hq1 : q-(d:ℤ)*N=1 := by omega
  have hqR : (q:ℝ)-(d:ℝ)*(N:ℝ)=1 := by exact_mod_cast hq1
  rw [hd2] at hq hqR
  norm_num at hq hqR
  linarith

private theorem rational_open_unit_three (x : ℝ) (N q : ℤ) (d : ℕ)
    (hd : 0<d) (hD : d≤3) (hq : (q:ℝ)=(d:ℝ)*x)
    (hx : (N:ℝ)<x ∧ x<(N:ℝ)+1) :
    x=(N:ℝ)+1/3 ∨ x=(N:ℝ)+1/2 ∨ x=(N:ℝ)+2/3 := by
  have H := rational_in_open_unit x N q d hd hq hx
  have hc : (d=2 ∧ q-(d:ℤ)*N=1) ∨
      (d=3 ∧ q-(d:ℤ)*N=1) ∨ (d=3 ∧ q-(d:ℤ)*N=2) := by omega
  rcases hc with ⟨hd2,hq1⟩ | ⟨hd3,hq1⟩ | ⟨hd3,hq2⟩
  · exact Or.inr (Or.inl (rational_open_unit_two x N q d hd (by omega) hq hx))
  · have H' : (q:ℝ)-(d:ℝ)*(N:ℝ)=1 := by exact_mod_cast hq1
    rw [hd3] at H' hq
    norm_num at H' hq
    exact Or.inl (by linarith)
  · have H' : (q:ℝ)-(d:ℝ)*(N:ℝ)=2 := by exact_mod_cast hq2
    rw [hd3] at H' hq
    norm_num at H' hq
    exact Or.inr (Or.inr (by linarith))

/-- Two distinct rational interval endpoints with denominators at most two
always contain an integer. With denominators at most three, every scale
m≥2 has an integral grid point. Both cases allow negative endpoints. -/
theorem small_interval_grid (x y : ℝ) (hxy : x<y)
    (d e : ℕ) (hd : 0<d) (he : 0<e) (D : ℕ) (hD : D≤3)
    (hdD : d≤D) (heD : e≤D) (q r : ℤ)
    (hq : (q:ℝ)=(d:ℝ)*x) (hr : (r:ℝ)=(e:ℝ)*y)
    (m : ℤ) (hm : 1≤m) (hm3 : D=3→2≤m) :
    ∃ z : ℤ, (m:ℝ)*x≤(z:ℝ) ∧ (z:ℝ)≤(m:ℝ)*y := by
  let N := ⌊x⌋
  have hNx : (N:ℝ)≤x := Int.floor_le x
  have hxN : x<(N:ℝ)+1 := Int.lt_floor_add_one x
  have hmR : 0≤(m:ℝ) := by exact_mod_cast (show 0≤m by omega)
  by_cases hxEq : x=(N:ℝ)
  · exact ⟨m*N,by rw [Int.cast_mul,hxEq],by
      rw [Int.cast_mul,← hxEq]; exact mul_le_mul_of_nonneg_left hxy.le hmR⟩
  by_cases hyN : (N:ℝ)+1≤y
  · refine ⟨m*(N+1),?_,?_⟩
    · push_cast; exact mul_le_mul_of_nonneg_left hxN.le hmR
    · push_cast; exact mul_le_mul_of_nonneg_left hyN hmR
  have hxU : (N:ℝ)<x ∧ x<(N:ℝ)+1 := ⟨lt_of_le_of_ne hNx (fun h => hxEq h.symm),hxN⟩
  have hyU : (N:ℝ)<y ∧ y<(N:ℝ)+1 := ⟨hxU.1.trans hxy,lt_of_not_ge hyN⟩
  by_cases hD2 : D≤2
  · have Hx := rational_open_unit_two x N q d hd (hdD.trans hD2) hq hxU
    have Hy := rational_open_unit_two y N r e he (heD.trans hD2) hr hyU
    exfalso; linarith
  have hD3 : D=3 := by omega
  have hm2 : 2≤m := hm3 hD3
  have hX := rational_open_unit_three x N q d hd (hdD.trans hD) hq hxU
  have hY := rational_open_unit_three y N r e he (heD.trans hD) hr hyU
  have hInterval : (x≤(N:ℝ)+1/3 ∧ (N:ℝ)+1/2≤y) ∨
      (x≤(N:ℝ)+1/2 ∧ (N:ℝ)+2/3≤y) := by
    rcases hX with Hx|Hx|Hx <;> rcases hY with Hy|Hy|Hy
    all_goals first | (exfalso; linarith) | (left; constructor <;> linarith) | (right; constructor <;> linarith)
  let a := m/2
  let b := m-a
  have hA : m≤3*a ∧ 2*a≤m := by
    dsimp [a]
    have H := Int.emod_add_mul_ediv m 2
    have hmod0 := Int.emod_nonneg m (by decide : (2:ℤ)≠0)
    have hmod1 := Int.emod_lt_of_pos m (by decide : (0:ℤ)<2)
    omega
  have hB : m≤2*b ∧ 3*b≤2*m := by
    dsimp [b,a]
    have H := Int.emod_add_mul_ediv m 2
    have hmod0 := Int.emod_nonneg m (by decide : (2:ℤ)≠0)
    have hmod1 := Int.emod_lt_of_pos m (by decide : (0:ℤ)<2)
    omega
  rcases hInterval with H|H
  · refine ⟨m*N+a,?_,?_⟩
    · have h1 := mul_le_mul_of_nonneg_left H.1 hmR
      have h2 : (m:ℝ)≤3*(a:ℝ) := by exact_mod_cast hA.1
      push_cast; nlinarith
    · have h1 := mul_le_mul_of_nonneg_left H.2 hmR
      have h2 : 2*(a:ℝ)≤(m:ℝ) := by exact_mod_cast hA.2
      push_cast; nlinarith
  · refine ⟨m*N+b,?_,?_⟩
    · have h1 := mul_le_mul_of_nonneg_left H.1 hmR
      have h2 : (m:ℝ)≤2*(b:ℝ) := by exact_mod_cast hB.1
      push_cast; nlinarith
    · have h1 := mul_le_mul_of_nonneg_left H.2 hmR
      have h2 : 3*(b:ℝ)≤2*(m:ℝ) := by exact_mod_cast hB.2
      push_cast; nlinarith

private theorem stripe_grid_between_one_dim (g : I→Fin 1→ℤ) (l : I→ℤ)
    (x y : Fin 1→ℝ) (hx : RealStripe g l x) (hy : RealStripe g l y)
    (hxy : x 0<y 0) (m : ℤ) (hm : 0<m) (z : ℤ)
    (hz : (m:ℝ)*x 0≤z ∧ (z:ℝ)≤(m:ℝ)*y 0) :
    ∃ q : Fin 1→ℤ, StripeGrid g l m q := by
  let p := (z:ℝ)/(m:ℝ)
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hp : x 0≤p ∧ p≤y 0 := ⟨(le_div_iff₀ hmR).2 (by simpa [mul_comm] using hz.1),
    (div_le_iff₀ hmR).2 (by simpa [mul_comm] using hz.2)⟩
  let b := (p-x 0)/(y 0-x 0)
  let a := 1-b
  have hb : 0≤b := div_nonneg (sub_nonneg.mpr hp.1) (sub_pos.mpr hxy).le
  have hb1 : b≤1 := (div_le_one (sub_pos.mpr hxy)).2 (by linarith [hp.2])
  have ha : 0≤a := sub_nonneg.mpr hb1
  have hab : a+b=1 := by dsimp [a]; ring
  have H := stripeSet_convex g l hx hy ha hb hab
  let w : Fin 1→ℝ := fun _ => p
  have hW : a • x+b • y=w := by
    funext i
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    change a*x 0+b*y 0=p
    dsimp [a,b]
    calc
      _ = x 0+(p-x 0)/(y 0-x 0)*(y 0-x 0) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ (sub_pos.mpr hxy).ne']; ring
  have hw : RealStripe g l w := hW ▸ H
  let d := m.toNat
  have hd : (d:ℤ)=m := Int.toNat_of_nonneg hm.le
  have hdR : (d:ℝ)=(m:ℝ) := by exact_mod_cast hd
  have hQ : ∀ j : Fin 1, (z:ℝ)=(d:ℝ)*w j := by
    intro j; dsimp [w,p]; rw [hdR,mul_comm,div_mul_cancel₀ _ hmR.ne']
  refine ⟨fun _=>z,?_⟩
  have Hgrid := stripe_grid_of_scaled_real g l w hw d (fun _=>z) hQ
  rw [hd] at Hgrid
  exact Hgrid

/-- Complete one-dimensional small determinant terminal stripe grid for
D≤3, using the actual affinely independent extreme vertices and Cramer bounds. -/
theorem one_dim_small_three_grid [Fintype I]
    (g : I→Fin 1→ℤ) (l : I→ℤ) (D : ℕ) (hD3 : D≤3)
    (hspan : ∀ v : Fin 1→ℤ, ∃ w : I→ℤ, ∀ j,(∑ i,w i*g i j)=v j)
    (hD : ∀ f : Fin 1→I,(Matrix.of (fun i j => g (f i) j) : Matrix (Fin 1) (Fin 1) ℤ).det.natAbs≤D)
    (x : Fin 1→ℝ) (hx : StrictStripe g l x)
    (m : ℤ) (hm : 1≤m) (hm3 : D=3→2≤m) :
    ∃ q : Fin 1→ℤ, StripeGrid g l m q := by
  obtain ⟨v,hv,hstripe,f,b,hdet,hsol⟩ := stripe_active_vertex_simplex g l
    (stripeSet_compact_of_intrinsic_rows g l hspan) x hx
  have hne : v 0 0≠v 1 0 := by
    intro H
    have hV : v 0=v 1 := by
      funext i
      have hi : i=0 := Subsingleton.elim _ _
      simpa [hi] using H
    exact (by decide : (0:Fin 2)≠1) (hv.injective hV)
  have H := fun a => active_stripe_vertex_denominator g l D hD (v a) (hstripe a)
    (f a) (b a) (hdet a) (hsol a)
  choose d hd hDd q hq hGrid using H
  rcases lt_or_gt_of_ne hne with Hlt|Hgt
  · obtain ⟨z,hz⟩ := small_interval_grid (v 0 0) (v 1 0) Hlt (d 0) (d 1)
      (hd 0) (hd 1) D hD3 (hDd 0) (hDd 1) (q 0 0) (q 1 0) (hq 0 0) (hq 1 0) m hm hm3
    exact stripe_grid_between_one_dim g l (v 0) (v 1) (hstripe 0) (hstripe 1) Hlt m (by omega) z hz
  · obtain ⟨z,hz⟩ := small_interval_grid (v 1 0) (v 0 0) Hgt (d 1) (d 0)
      (hd 1) (hd 0) D hD3 (hDd 1) (hDd 0) (q 1 0) (q 0 0) (hq 1 0) (hq 0 0) m hm hm3
    exact stripe_grid_between_one_dim g l (v 1) (v 0) (hstripe 1) (hstripe 0) Hgt m (by omega) z hz

private theorem grid_from_integer_ray_sum {k : ℕ} {ι : Type*} [Fintype ι]
    (g : I→Fin k→ℤ) (l : I→ℤ) (R : ι→Fin (k+1)→ℤ)
    (hR : ∀ i, StripeGrid g l (R i 0) (Fin.tail (R i))) (m : ℤ)
    (n : ι→ℤ) (hn : ∀ i,0≤n i) (hN : ∑ i,n i*R i 0=m) :
    ∃ q : Fin k→ℤ, StripeGrid g l m q := by
  let p := fun c => ∑ i,n i*R i c
  let β := fun i => (n i:ℝ)
  have hrep : ∀ c,(p c:ℝ)=∑ i,β i*(R i c:ℝ) := by intro c; simp [p,β]
  have hp : p 0=m := hN
  exact ⟨Fin.tail p, hp ▸ stripe_grid_of_ray_combination g l R hR p β
    (fun i => by change 0≤(n i:ℝ); exact_mod_cast hn i) hrep⟩

/-- Complete one-dimensional terminal stripes at determinant four or five.
The gcd-one case uses the normalized coin theorem; the nontrivial gcd cases
have either equal heights or normalized maximum and gcd both two. -/
theorem one_dim_small_four_five_grid [Fintype I]
    (g : I→Fin 1→ℤ) (l : I→ℤ) (D : ℕ) (hD4 : 4≤D) (hD5 : D≤5)
    (hspan : ∀ v : Fin 1→ℤ, ∃ w : I→ℤ, ∀ j,(∑ i,w i*g i j)=v j)
    (hD : ∀ f : Fin 1→I,(Matrix.of (fun i j => g (f i) j) : Matrix (Fin 1) (Fin 1) ℤ).det.natAbs≤D)
    (x : Fin 1→ℝ) (hx : StrictStripe g l x) (m : ℤ)
    (hm : ((D:ℤ)-1)*((D:ℤ)-2)≤m) :
    ∃ q : Fin 1→ℤ, StripeGrid g l m q := by
  classical
  obtain ⟨v,hv,hstripe,f,b,hdet,hsol⟩ := stripe_active_vertex_simplex g l
    (stripeSet_compact_of_intrinsic_rows g l hspan) x hx
  have H := fun a => active_stripe_vertex_denominator g l D hD (v a) (hstripe a)
    (f a) (b a) (hdet a) (hsol a)
  choose d hd hDd q hq hGrid using H
  let R := fun i => (Fin.cons (d i:ℤ) (q i) : Fin 2→ℤ)
  have hR : ∀ i, StripeGrid g l (R i 0) (Fin.tail (R i)) := by intro i; simpa [R] using hGrid i
  have hRdet : (Matrix.of (fun c i => R i c) : Matrix (Fin 2) (Fin 2) ℤ).det≠0 :=
    lifted_ray_det_ne_zero v d q hd hq (augmented_det_of_affineIndependent v hv)
  obtain ⟨h,W,hh,w,hw,hg,hcap⟩ := normalize_bounded_denominators d D hd hDd
  have hDcase : D=4 ∨ D=5 := by omega
  have hm6 : 6≤m := by rcases hDcase with rfl|rfl <;> norm_num at hm <;> omega
  have hpos : ∀ i,0<R i 0 := fun i => by simpa [R] using (show (0:ℤ)<(d i:ℤ) by exact_mod_cast hd i)
  have hEq : ∀ i,R i 0=(h:ℤ)*(w i:ℤ) := fun i => by
    simpa [R] using congrArg (fun n : ℕ => (n:ℤ)) (hw i).2.1
  have hdiv : ∀ i,(h:ℤ) ∣ R i 0 := fun i => ⟨w i,hEq i⟩
  have hcoin := normalized_integer_coin_conductor w (fun i => (hw i).1) hg W
    (fun i => (hw i).2.2) h (by exact_mod_cast hh) (fun i => R i 0) hEq
  by_cases h1 : h=1
  · have hW : W≤D := by simpa [h1] using hcap
    have hWp : 1≤W := (hw 0).1.trans_le (hw 0).2.2
    have hCW : ((W:ℤ)-1)*((W:ℤ)-2)≤((D:ℤ)-1)*((D:ℤ)-2) := by
      by_cases hW1 : W=1
      · rw [hW1]; norm_num; exact mul_nonneg (by omega) (by omega)
      · exact mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have hDivm : (h:ℤ)∣m := by simp [h1]
    have hbound : (h:ℤ)*(((W:ℤ)-1)*((W:ℤ)-2))≤m := by simp [h1]; exact hCW.trans hm
    obtain ⟨n,hn,hN⟩ := hcoin m hDivm hbound
    exact grid_from_integer_ray_sum g l R hR m n hn hN
  · have hh2 : 2≤h := by omega
    by_cases hW1 : W=1
    · have hD' : h≤D := by simpa [hW1] using hcap
      have hw1 : ∀ i,w i=1 := fun i => by have H := hw i; omega
      have hR1 : ∀ i,R i 0=(h:ℤ) := by intro i; simp [hEq i,hw1 i]
      have hheight : (∑ i,R i 0)+(h:ℤ)*(((W:ℤ)-1)*((W:ℤ)-2)-1)≤m := by
        simp [hR1,hW1]
        omega
      exact stripe_grid_simplex_height_bound_of_det g l R hR h (((W:ℤ)-1)*((W:ℤ)-2)) m
        (by exact_mod_cast hh) hpos hdiv hRdet hcoin hheight
    · have hW2 : 2≤W := by have H := hw 0; omega
      have hh' : h=2 := by
        by_contra! H
        have hge : 6≤h*W := Nat.mul_le_mul (by omega : 3≤h) hW2
        omega
      have hW' : W=2 := by
        by_contra! H
        have hge : 6≤h*W := Nat.mul_le_mul hh2 (by omega : 3≤W)
        omega
      have hRcap : ∀ i,R i 0≤4 := by intro i; rw [hEq i,hh']; norm_num; have H := (hw i).2.2; omega
      have hSum : (∑ i,R i 0)≤8 := by rw [Fin.sum_univ_two]; linarith [hRcap 0,hRcap 1]
      have hheight : (∑ i,R i 0)+(h:ℤ)*(((W:ℤ)-1)*((W:ℤ)-2)-1)≤m := by
        rw [hh',hW']; norm_num; omega
      exact stripe_grid_simplex_height_bound_of_det g l R hR h (((W:ℤ)-1)*((W:ℤ)-2)) m
        (by exact_mod_cast hh) hpos hdiv hRdet hcoin hheight

private theorem nonprimitive_positive_factor (r : Fin 2→ℤ) (hr : r≠0) (hp : ¬PrimitiveRow r) :
    ∃ c : ℕ, 2≤c ∧ ∃ u : Fin 2→ℤ, ∀ j,r j=(c:ℤ)*u j := by
  let c := Nat.setGcd (Set.range (fun i => (r i).natAbs))
  have hdiv : ∀ i,c ∣ (r i).natAbs := fun i => Nat.setGcd_dvd_of_mem ⟨i,rfl⟩
  have h0 : c≠0 := by
    intro hz
    apply hr
    funext j
    have H := hdiv j
    rw [hz,zero_dvd_iff] at H
    exact Int.natAbs_eq_zero.mp H
  have h1 : c≠1 := hp
  have H : ∀ i, ∃ u : ℤ,r i=(c:ℤ)*u := fun i => Int.natCast_dvd.mpr (hdiv i)
  choose u hu using H
  exact ⟨c,by omega,u,hu⟩

/-- Every actual extreme vertex of a two-dimensional reduced presentation
with nonzero nonprimitive rows and full minors at most five is half-integral.
Only the two independent active rows are factored; no assumption is made
about the contents of discarded redundant rows. -/
theorem two_dim_nonprimitive_vertex_half_integral [Fintype I]
    (g : I→Fin 2→ℤ) (l : I→ℤ) (D : ℕ) (hD5 : D≤5)
    (hD : ∀ f : Fin 2→I,(Matrix.of (fun i j => g (f i) j) : Matrix (Fin 2) (Fin 2) ℤ).det.natAbs≤D)
    (S : Finset I) (hEq : ∀ x, RealStripe g l x ↔ ∀ i∈S, RowWeak g l x i)
    (hNZ : ∀ i∈S,g i≠0) (hNP : ∀ i∈S,¬PrimitiveRow (g i))
    (v : Fin 2→ℝ) (hv : v∈(stripeSet g l).extremePoints ℝ) :
    ∃ q : Fin 2→ℤ, ∀ j,(q j:ℝ)=2*v j := by
  classical
  let gS : S→Fin 2→ℤ := fun i => g i.1
  let lS : S→ℤ := fun i => l i.1
  have heq : stripeSet gS lS=stripeSet g l := by
    ext z
    constructor
    · intro hz; exact (hEq z).2 (fun i hi => hz ⟨i,hi⟩)
    · intro hz i; exact hz i.1
  have hvS : v∈(stripeSet gS lS).extremePoints ℝ := by rwa [heq]
  obtain ⟨f,b,hdet,hsol⟩ := extreme_full_active_panel gS lS v hvS
  have H : ∀ i : Fin 2, ∃ c : ℕ, 2≤c ∧ ∃ u : Fin 2→ℤ,
      ∀ j,g (f i).1 j=(c:ℤ)*u j := fun i =>
    nonprimitive_positive_factor (g (f i).1) (hNZ (f i).1 (f i).2) (hNP (f i).1 (f i).2)
  choose c hc u hu using H
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of (fun i j => g (f i).1 j)
  let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of u
  have hA : A=Matrix.of (fun i j => (c i:ℤ)*B i j) := by ext i j; exact hu i j
  have hB : B.det≠0 := by
    intro hz; apply hdet; change A.det=0; rw [hA,det_mul_column,hz,mul_zero]
  have hprod : c 0*c 1*B.det.natAbs≤D := by
    have H' := hD (fun i => (f i).1)
    change A.det.natAbs≤D at H'
    rw [hA,det_mul_column,Int.natAbs_mul,Fin.prod_univ_two,Int.natAbs_mul] at H'
    simpa using H'
  have hBpos : 1≤B.det.natAbs := Int.natAbs_pos.mpr hB
  have hc0 : c 0=2 := by
    by_contra! hn
    have H1 : 6≤c 0*c 1 := Nat.mul_le_mul (show 3≤c 0 by have := hc 0; omega) (hc 1)
    have H2 : 6≤c 0*c 1*B.det.natAbs := by simpa using Nat.mul_le_mul H1 hBpos
    omega
  have hc1 : c 1=2 := by
    by_contra! hn
    have H1 : 6≤c 0*c 1 := Nat.mul_le_mul (hc 0) (show 3≤c 1 by have := hc 1; omega)
    have H2 : 6≤c 0*c 1*B.det.natAbs := by simpa using Nat.mul_le_mul H1 hBpos
    omega
  have hB1 : B.det.natAbs=1 := by rw [hc0,hc1] at hprod; omega
  have hC : ∀ i : Fin 2,c i=2 := by intro i; fin_cases i <;> assumption
  have hsolB : ∀ i, ∑ j,(B i j:ℝ)*(2*v j)=(b i:ℝ) := by
    intro i
    have H' := hsol i
    change (∑ j,(g (f i).1 j:ℝ)*v j)=(b i:ℝ) at H'
    calc
      _ = ∑ j,(g (f i).1 j:ℝ)*v j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hu i j,hC i]
        change (u i j:ℝ)*(2*v j)=((2*(u i j):ℤ):ℝ)*v j
        push_cast; ring
      _ = _ := H'
  obtain ⟨d,_,hd,q,hq⟩ := integer_cramer_denominator B b (fun j => 2*v j) hB hsolB
  rw [hB1] at hd
  subst d
  exact ⟨q,fun j => by simpa using hq j⟩

/-- Actual two-dimensional terminal nonprimitive carrier at determinant four
or five. Half-integral extreme vertices give height-two lifted rays; the
simplex fundamental-parallelepiped bound is at most four. -/
theorem two_dim_small_nonprimitive_grid [Fintype I]
    (g : I→Fin 2→ℤ) (l : I→ℤ) (D : ℕ) (hD4 : 4≤D) (hD5 : D≤5)
    (hspan : ∀ v : Fin 2→ℤ, ∃ w : I→ℤ, ∀ j,(∑ i,w i*g i j)=v j)
    (hD : ∀ f : Fin 2→I,(Matrix.of (fun i j => g (f i) j) : Matrix (Fin 2) (Fin 2) ℤ).det.natAbs≤D)
    (S : Finset I) (hEq : ∀ x, RealStripe g l x ↔ ∀ i∈S, RowWeak g l x i)
    (hNZ : ∀ i∈S,g i≠0) (hNP : ∀ i∈S,¬PrimitiveRow (g i))
    (x : Fin 2→ℝ) (hx : StrictStripe g l x) (m : ℤ)
    (hm : ((D:ℤ)-1)*((D:ℤ)-2)≤m) :
    ∃ q : Fin 2→ℤ, StripeGrid g l m q := by
  classical
  obtain ⟨v,hv,he⟩ := stripe_extreme_vertex_simplex g l
    (stripeSet_compact_of_intrinsic_rows g l hspan) (stripe_interior_nonempty g l x hx)
  have H := fun a => two_dim_nonprimitive_vertex_half_integral g l D hD5 hD S hEq hNZ hNP (v a) (he a)
  choose q hq using H
  let R := fun i => (Fin.cons (2:ℤ) (q i) : Fin 3→ℤ)
  have hR : ∀ i, StripeGrid g l (R i 0) (Fin.tail (R i)) := by
    intro i
    have Hgrid := stripe_grid_of_scaled_real g l (v i) (he i).1 2 (q i) (by simpa using hq i)
    simpa [R] using Hgrid
  have hRdet : (Matrix.of (fun c i => R i c) : Matrix (Fin 3) (Fin 3) ℤ).det≠0 :=
    lifted_ray_det_ne_zero v (fun _ => 2) q (by intro; decide)
      (by simpa using hq) (augmented_det_of_affineIndependent v hv)
  have hcoin : ∀ a : ℤ,(2:ℤ)∣a → (2:ℤ)*0≤a →
      ∃ n : Fin 3→ℤ, (∀ i,0≤n i) ∧ ∑ i,n i*R i 0=a := by
    intro a ha ha0
    obtain ⟨u,hu⟩ := ha
    have hu0 : 0≤u := by omega
    refine ⟨fun i => if i=0 then u else 0,fun i => by change 0≤(if i=0 then u else 0); split <;> omega,?_⟩
    simp [R,hu,mul_comm]
  have hDcase : D=4 ∨ D=5 := by omega
  have hm6 : 6≤m := by rcases hDcase with rfl|rfl <;> norm_num at hm <;> omega
  exact stripe_grid_simplex_height_bound_of_det g l R hR 2 0 m (by decide)
    (fun i => by simp [R]) (fun i => by simp [R]) hRdet hcoin (by simp [R]; omega)

private theorem nonprimitive_minimal_dimension [Fintype I] {k : ℕ}
    (g : I→Fin (k+1)→ℤ) (l : I→ℤ) (D : ℕ)
    (hspan : ∀ v : Fin (k+1)→ℤ, ∃ w : I→ℤ, ∀ j,(∑ i,w i*g i j)=v j)
    (hD : ∀ f : Fin (k+1)→I,(Matrix.of (fun i j => g (f i) j) :
      Matrix (Fin (k+1)) (Fin (k+1)) ℤ).det.natAbs≤D)
    (S : Finset I) (hEq : ∀ x,RealStripe g l x ↔ ∀ i∈S,RowWeak g l x i)
    (hNZ : ∀ i∈S,g i≠0) (hNP : ∀ i∈S,¬PrimitiveRow (g i))
    (x : Fin (k+1)→ℝ) (hx : StrictStripe g l x) : 2^(k+1)≤D := by
  classical
  let gS : S→Fin (k+1)→ℤ := fun i => g i.1
  let lS : S→ℤ := fun i => l i.1
  have heq : stripeSet gS lS=stripeSet g l := by
    ext z
    constructor
    · intro hz; exact (hEq z).2 (fun i hi => hz ⟨i,hi⟩)
    · intro hz i; exact hz i.1
  have hC := stripeSet_compact_of_intrinsic_rows g l hspan
  obtain ⟨v,hv⟩ := hC.extremePoints_nonempty ⟨x,hx.1⟩
  have hvS : v∈(stripeSet gS lS).extremePoints ℝ := by rwa [heq]
  obtain ⟨f,_,hdet,_⟩ := extreme_full_active_panel gS lS v hvS
  have H : ∀ i : Fin (k+1),∃ c : ℤ,2≤c.natAbs ∧ ∃ u : Fin (k+1)→ℤ,
      ∀ j,g (f i).1 j=c*u j := fun i =>
    nonprimitive_row_factor (g (f i).1) (hNZ (f i).1 (f i).2) (hNP (f i).1 (f i).2)
  choose c hc u hu using H
  let A : Matrix (Fin (k+1)) (Fin (k+1)) ℤ := Matrix.of (fun i j => g (f i).1 j)
  let B : Matrix (Fin (k+1)) (Fin (k+1)) ℤ := Matrix.of u
  have hA : A=Matrix.of (fun i j => c i*B i j) := by ext i j; exact hu i j
  have hB : B.det≠0 := by
    intro hz; apply hdet; change A.det=0; rw [hA,det_mul_column,hz,mul_zero]
  exact terminal_nonprimitive_dimension_bound B c D hc hB (by rw [←hA]; exact hD (fun i => (f i).1))

/-- The sharp positive integer conductor, including the determinant-one and
determinant-two exceptions where the positive scale starts at one. -/
def positiveConductor (D : ℕ) : ℤ := max 1 (((D:ℤ)-1)*((D:ℤ)-2))

/-- Complete small determinant all-dimension stripe conductor for D=1..5.
Choose a genuine primitive facet whenever a minimal row is primitive. If no
retained row is primitive, the full nonprimitive panel restricts the remaining
dimension to at most two, where the distinct rational interval, normalized
coin, and half-integral vertex branches above close it exactly. -/
theorem small_determinant_all_dimension_stripe [Fintype I]
    (n D : ℕ) (hD1 : 1≤D) (hD5 : D≤5) (m : ℤ) (hm : positiveConductor D≤m) :
    ∀ (g : I→Fin n→ℤ) (l : I→ℤ),
      (∀ v : Fin n→ℤ,∃ w : I→ℤ,∀ j,(∑ i,w i*g i j)=v j)→
      (∀ f : Fin n→I,(Matrix.of (fun i j => g (f i) j) : Matrix (Fin n) (Fin n) ℤ).det.natAbs≤D)→
      ∀ x : Fin n→ℝ,StrictStripe g l x→∃ q : Fin n→ℤ,StripeGrid g l m q := by
  classical
  have hm1 : 1≤m := (le_max_left _ _).trans hm
  have hmRaw : ((D:ℤ)-1)*((D:ℤ)-2)≤m := (le_max_right _ _).trans hm
  induction n with
  | zero => intro g l hspan hD x hx; exact zero_dimension_stripe_grid g l x hx.1 m (by omega)
  | succ k ih =>
    intro g l hspan hD x hx
    obtain ⟨S,hEq,hmin⟩ := minimal_stripe_rows g l
    have hNZ : ∀ i∈S,g i≠0 := by
      intro i hi; obtain ⟨y,_,hy⟩ := hmin i hi
      exact nonredundant_row_nonzero g l x hx.1 i y hy
    by_cases H : ∃ i∈S,PrimitiveRow (g i)
    · obtain ⟨i,hi,hprim⟩ := H
      obtain ⟨y,hy,hbad⟩ := hmin i hi
      obtain ⟨b,_,v,hv,O,hO,hvO,hrel⟩ :=
        nonredundant_row_relative_facet g l S hEq hNZ x hx i hi y hy hbad
      obtain ⟨T,hspan',hD',⟨x',hx'⟩,hLift⟩ :=
        primitive_relative_facet_descent g l D hspan hD i hprim b v hv O hO hvO hrel
      obtain ⟨q,hq⟩ := ih (projected g T) (restrictedLower g T l b) hspan' hD' x' hx'
      exact ⟨liftGrid T m b q,hLift m q hq⟩
    · have hNP : ∀ i∈S,¬PrimitiveRow (g i) := fun i hi hp=>H ⟨i,hi,hp⟩
      have hPow := nonprimitive_minimal_dimension g l D hspan hD S hEq hNZ hNP x hx
      have hk : k≤1 := by
        by_contra! H'
        have Hpow : 2^3≤2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
        norm_num at Hpow
        omega
      have hk01 : k=0 ∨ k=1 := by omega
      rcases hk01 with rfl|rfl
      · by_cases hD3 : D≤3
        · exact one_dim_small_three_grid g l D hD3 hspan hD x hx m hm1
            (fun h => by rw [h] at hmRaw; norm_num at hmRaw; omega)
        · exact one_dim_small_four_five_grid g l D (by omega) hD5 hspan hD x hx m hmRaw
      · norm_num at hPow
        exact two_dim_small_nonprimitive_grid g l D hPow hD5 hspan hD S hEq hNZ hNP x hx m hmRaw

/-- Complete all-determinant all-dimension positive stripe conductor. There is
no remaining small-determinant, geometric, coin or recursive premise. -/
theorem all_intrinsic_determinant_stripe [Fintype I]
    (g : I→Fin k→ℤ) (l : I→ℤ) (D : ℕ) (hD1 : 1≤D)
    (hspan : ∀ v : Fin k→ℤ,∃ w : I→ℤ,∀ j,(∑ i,w i*g i j)=v j)
    (hD : ∀ f : Fin k→I,(Matrix.of (fun i j => g (f i) j) : Matrix (Fin k) (Fin k) ℤ).det.natAbs≤D)
    (x : Fin k→ℝ) (hx : StrictStripe g l x) (m : ℤ) (hm : positiveConductor D≤m) :
    ∃ q : Fin k→ℤ,StripeGrid g l m q := by
  by_cases h : D≤5
  · exact small_determinant_all_dimension_stripe k D hD1 h m hm g l hspan hD x hx
  · exact large_determinant_all_dimension_stripe k D (by omega) m
      ((le_max_right _ _).trans hm) g l hspan hD x hx

/-- Complete all-determinant actual capped categorical table under the
literal positive stripe and verified marginal kernel chart. The conductor is
max(1,(D−1)(D−2)) for every intrinsic determinant cap and every dimension. -/
theorem actual_capped_marginal_all_intrinsic_determinants [Fintype I] {C : Type*}
    {A : C→Type*} [∀ c,DecidableEq (A c)] (lab : ∀ c, I→A c)
    (g : I→Fin k→ℤ) (z₀ l U : I→ℤ) (D : ℕ) (hD1 : 1≤D)
    (hspan : ∀ v : Fin k→ℤ,∃ w : I→ℤ,∀ j,(∑ i,w i*g i j)=v j)
    (hD : ∀ f : Fin k→I,(Matrix.of (fun i j => g (f i) j) :
      Matrix (Fin k) (Fin k) ℤ).det.natAbs≤D)
    (hlo : ∀ i,0≤z₀ i+l i) (hhi : ∀ i,z₀ i+l i+1≤U i)
    (hker : ∀ c a v,marginal (lab c) (fun i => g i a) v=0)
    (x : Fin k→ℝ) (hx : StrictStripe g l x) (m : ℤ) (hm : positiveConductor D≤m) :
    ∃ z : I→ℤ, (∀ i,0≤z i ∧ z i≤m*U i) ∧
      ∀ c v,marginal (lab c) z v=m*marginal (lab c) z₀ v := by
  obtain ⟨q,hq⟩ := all_intrinsic_determinant_stripe g l D hD1 hspan hD x hx m hm
  have hm0 : 0≤m := le_trans (by norm_num : (0:ℤ)≤1) ((le_max_left _ _).trans hm)
  refine ⟨actualGridTable g z₀ m q,?_,?_⟩
  · intro i
    have H := hq i
    unfold actualGridTable
    constructor
    · nlinarith [mul_nonneg hm0 (hlo i),H.1]
    · nlinarith [mul_le_mul_of_nonneg_left (hhi i) hm0,H.2]
  · intro c v
    exact actualGridTable_marginal (lab c) g z₀ m q v (fun a => hker c a v)

#print axioms small_interval_grid
#print axioms one_dim_small_three_grid
#print axioms one_dim_small_four_five_grid
#print axioms two_dim_nonprimitive_vertex_half_integral
#print axioms two_dim_small_nonprimitive_grid
#print axioms small_determinant_all_dimension_stripe
#print axioms all_intrinsic_determinant_stripe
#print axioms actual_capped_marginal_all_intrinsic_determinants

end D5.S3.Combinatorics.Probability.CategoricalSmallDeterminantConductor
