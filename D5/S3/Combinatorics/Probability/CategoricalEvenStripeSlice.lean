/- GID: D5/S3/Combinatorics/Probability/CategoricalEvenStripeSlice
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalEvenStripeSlice
   mirror-E: none(waiver:even-scale-two-dimensional-slice)
   anchors: []
   utility: none
   digest: Exact even-scale rounding of actual two-dimensional stripe slices with coefficient two. -/
import D5.S3.Combinatorics.Probability.CategoricalFareyTerminalConductor
set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalEvenStripeSlice
open scoped BigOperators
open Matrix
open D5.S3.Combinatorics.Probability.CategoricalPrimitiveFacetDescent
open D5.S3.Combinatorics.Probability.CategoricalVertexDenominator
open D5.S3.Combinatorics.Probability.CategoricalStripeVertexGeometry

/-- A positive scale at least three hits any nontrivial interval whose
endpoints are integer thirds, including negative endpoints. -/
theorem thirds_interval_grid (a b : ℤ) (hab : a<b) (m : ℕ) (hm : 3≤m) :
    ∃ q : ℤ,(m:ℝ)*(a:ℝ)/3≤q ∧ (q:ℝ)≤(m:ℝ)*(b:ℝ)/3 := by
  let t : ℝ := (m:ℝ)*(a:ℝ)/3
  let q : ℤ := ⌈t⌉
  have hA : (a:ℝ)+1≤b := by exact_mod_cast (show a+1≤b by omega)
  have hM : (3:ℝ)≤m := by exact_mod_cast hm
  have hm0 : (0:ℝ)≤m := by positivity
  have H := mul_le_mul_of_nonneg_left hA hm0
  have hwidth : t+1≤(m:ℝ)*(b:ℝ)/3 := by dsimp [t]; nlinarith
  exact ⟨q,Int.le_ceil t,(Int.ceil_lt_add_one t).le.trans hwidth⟩

/-- A real closed stripe point with prescribed integral scaled first
coordinate. Convex interpolation uses actual feasible endpoints, even
when their second coordinates coincide. -/
private theorem real_stripe_projection_point {I : Type*}
    (g : I→Fin 2→ℤ) (l : I→ℤ) (m : ℕ) (hm : 0<m)
    (x y : Fin 2→ℝ) (hx : RealStripe g l x) (hy : RealStripe g l y)
    (q : ℤ) (hq : (m:ℝ)*x 0≤q ∧ (q:ℝ)≤(m:ℝ)*y 0) :
    ∃ v : Fin 2→ℝ,RealStripe g l v ∧ (m:ℝ)*v 0=q := by
  let p := (q:ℝ)/(m:ℝ)
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  have hp₁ : x 0≤p := (le_div_iff₀ hmR).2 (by simpa [mul_comm] using hq.1)
  have hp₂ : p≤y 0 := (div_le_iff₀ hmR).2 (by simpa [mul_comm] using hq.2)
  by_cases hxy : x 0=y 0
  · have H : x 0=p := le_antisymm hp₁ (by rwa [hxy])
    refine ⟨x,hx,?_⟩
    rw [H]
    dsimp [p]
    rw [mul_comm,div_mul_cancel₀ _ hmR.ne']
  · have hlt : x 0<y 0 := lt_of_le_of_ne (hp₁.trans hp₂) hxy
    let b := (p-x 0)/(y 0-x 0)
    let a := 1-b
    have hb : 0≤b := div_nonneg (sub_nonneg.mpr hp₁) (sub_pos.mpr hlt).le
    have hb1 : b≤1 := (div_le_one (sub_pos.mpr hlt)).2 (by linarith)
    have ha : 0≤a := sub_nonneg.mpr hb1
    have hab : a+b=1 := by dsimp [a]; ring
    let v : Fin 2→ℝ := a • x+b • y
    have hv : RealStripe g l v := stripeSet_convex g l hx hy ha hb hab
    have H : v 0=p := by
      change a*x 0+b*y 0=p
      dsimp [a,b]
      calc
        _ = x 0+(p-x 0)/(y 0-x 0)*(y 0-x 0) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']; ring
    refine ⟨v,hv,?_⟩
    rw [H]
    dsimp [p]
    rw [mul_comm,div_mul_cancel₀ _ hmR.ne']

/-- Exact even-scale rounding in a literal two-dimensional stripe slice.
Rows involving the second coordinate have second coefficient plus or minus
two and even fixed-coordinate coefficient. Once the first scaled coordinate is
integral, every second-coordinate lower and upper bound is integral. -/
theorem even_scale_two_dim_slice_grid {I : Type*}
    (g : I→Fin 2→ℤ) (l : I→ℤ) (m : ℕ) (hm : 0<m) (hev : 2∣m)
    (hrows : ∀ i,g i 1=0 ∨ ((g i 1=2 ∨ g i 1= -2) ∧ (2:ℤ)∣g i 0))
    (x y : Fin 2→ℝ) (hx : RealStripe g l x) (hy : RealStripe g l y)
    (q : ℤ) (hq : (m:ℝ)*x 0≤q ∧ (q:ℝ)≤(m:ℝ)*y 0) :
    ∃ z : Fin 2→ℤ,StripeGrid g l (m:ℤ) z ∧ z 0=q := by
  obtain ⟨v,hv,hv₀⟩ := real_stripe_projection_point g l m hm x y hx hy q hq
  let t : ℝ := (m:ℝ)*v 1
  let z₀ : ℤ := ⌊t⌋
  let z : Fin 2→ℤ := ![q,z₀]
  obtain ⟨c,hc⟩ := hev
  have hcZ : (m:ℤ)=2*(c:ℤ) := by exact_mod_cast hc
  have hcR : (m:ℝ)=2*(c:ℝ) := by exact_mod_cast hcZ
  have hmR : (0:ℝ)≤m := by positivity
  refine ⟨z,?_,by simp [z]⟩
  intro i
  have H := hv i
  simp [Fin.sum_univ_succ] at H
  have hl := mul_le_mul_of_nonneg_left H.1 hmR
  have hu := mul_le_mul_of_nonneg_left H.2 hmR
  have hr : (m:ℝ)*(l i:ℝ)≤(g i 1:ℝ)*t+(g i 0:ℝ)*q ∧
      (g i 1:ℝ)*t+(g i 0:ℝ)*q≤(m:ℝ)*((l i:ℝ)+1) := by
    have E : (m:ℝ)*((g i 0:ℝ)*v 0+(g i 1:ℝ)*v 1)=
        (g i 1:ℝ)*t+(g i 0:ℝ)*q := by
      dsimp [t]
      rw [← hv₀]
      ring
    rw [E] at hl hu
    exact ⟨hl,hu⟩
  change (m:ℤ)*l i≤g i ⬝ᵥ z ∧ g i ⬝ᵥ z≤(m:ℤ)*(l i+1)
  simp [dotProduct,Fin.sum_univ_succ,z]
  rcases hrows i with H0|⟨Hs,Hb⟩
  · rw [H0] at hr ⊢
    simp only [Int.cast_zero,zero_mul,zero_add,add_zero] at hr ⊢
    exact_mod_cast hr
  obtain ⟨b,hb⟩ := Hb
  rcases Hs with Hs|Hs
  · rw [Hs,hb] at hr ⊢
    have HL : ((c:ℤ)*l i-b*q:ℤ)≤z₀ := by
      apply Int.le_floor.mpr
      push_cast
      rw [hcR] at hr
      norm_num at hr
      nlinarith [hr.1]
    have HU : z₀≤(c:ℤ)*(l i+1)-b*q := by
      have HO : (z₀:ℝ)≤t := Int.floor_le t
      have HH : (z₀:ℝ)≤(((c:ℤ)*(l i+1)-b*q):ℤ) := by
        push_cast
        rw [hcR] at hr
        norm_num at hr
        nlinarith [hr.2]
      exact_mod_cast HH
    rw [hcZ]
    constructor <;> nlinarith
  · rw [Hs,hb] at hr ⊢
    have HL : b*q-(c:ℤ)*(l i+1)≤z₀ := by
      apply Int.le_floor.mpr
      push_cast
      rw [hcR] at hr
      norm_num at hr
      nlinarith [hr.2]
    have HU : z₀≤b*q-(c:ℤ)*l i := by
      have HO : (z₀:ℝ)≤t := Int.floor_le t
      have HH : (z₀:ℝ)≤((b*q-(c:ℤ)*l i):ℤ) := by
        push_cast
        rw [hcR] at hr
        norm_num at hr
        nlinarith [hr.1]
      exact_mod_cast HH
    rw [hcZ]
    constructor <;> nlinarith

#print axioms thirds_interval_grid
#print axioms even_scale_two_dim_slice_grid
end D5.S3.Combinatorics.Probability.CategoricalEvenStripeSlice
