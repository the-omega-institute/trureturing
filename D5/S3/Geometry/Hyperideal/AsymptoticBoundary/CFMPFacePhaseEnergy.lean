/- GID: D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPFacePhaseEnergy
   mirror-E: none(waiver:finite-detour-energy)
   anchors: []
   utility: none
   digest: Exact harmonic split optimum, finite-state monotone Bellman potential and contraction slack. -/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic
set_option autoImplicit false
open scoped BigOperators
namespace D5.S3.Geometry.Hyperideal.AsymptoticBoundary.CFMPFacePhaseEnergy

noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def harmonic (a : ι→ℝ) : ℝ := (∑ i, (a i)⁻¹)⁻¹

def split (a : ι→ℝ) (i : ι) : ℝ := harmonic a * (a i)⁻¹

theorem reciprocal_sum_pos (a : ι→ℝ) (ha : ∀ i,0<a i) :
    0<∑ i,(a i)⁻¹ := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  exact Finset.sum_pos' (fun i _=>inv_nonneg.mpr (ha i).le)
    ⟨j,Finset.mem_univ _,inv_pos.mpr (ha j)⟩

theorem split_sum (a : ι→ℝ) (ha : ∀ i,0<a i) :
    ∑ i, split a i=1 := by
  unfold split harmonic
  rw [←Finset.mul_sum]
  exact inv_mul_cancel₀ (reciprocal_sum_pos a ha).ne'

theorem split_pos (a : ι→ℝ) (ha : ∀ i,0<a i) (j : ι) :
    0<split a j :=
  mul_pos (inv_pos.mpr (reciprocal_sum_pos a ha)) (inv_pos.mpr (ha j))

theorem split_cost (a : ι→ℝ) (ha : ∀ i,0<a i) :
    ∑ i,a i*(split a i)^2=harmonic a := by
  have hterm (i : ι) : a i*(split a i)^2=(harmonic a)^2*(a i)⁻¹ := by
    unfold split
    field_simp [(ha i).ne']
  rw [Finset.sum_congr rfl (fun i _=>hterm i),←Finset.mul_sum]
  unfold harmonic
  field_simp [(reciprocal_sum_pos a ha).ne']

/-- The weighted finite split minimum, even without nonnegativity of
the comparison coefficients. -/
theorem split_optimal (a p : ι→ℝ) (ha : ∀ i,0<a i)
    (hp : ∑ i,p i=1) :
    harmonic a≤∑ i,a i*(p i)^2 := by
  have hh := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (R:=ℝ)
      (r:=p) (f:=fun i=>a i*(p i)^2) (g:=fun i=>(a i)⁻¹)
      Finset.univ
      (fun i _=>mul_nonneg (ha i).le (sq_nonneg _))
      (fun i _=>inv_nonneg.mpr (ha i).le)
      (fun i _=>by
        have h : a i*(p i)^2*(a i)⁻¹=(p i)^2 := by
          field_simp [(ha i).ne']
        exact h.ge)
  rw [hp,one_pow] at hh
  unfold harmonic
  rw [←one_div]
  exact (div_le_iff₀ (reciprocal_sum_pos a ha)).2 hh

theorem harmonic_mono (a b : ι→ℝ) (ha : ∀ i,0<a i)
    (hab : ∀ i,a i≤b i) :
    harmonic a≤harmonic b := by
  have hb (i : ι) : 0<b i := (ha i).trans_le (hab i)
  have hs : ∑ i,(b i)⁻¹≤∑ i,(a i)⁻¹ := by
    apply Finset.sum_le_sum
    intro i _
    simpa [one_div] using one_div_le_one_div_of_le (ha i) (hab i)
  unfold harmonic
  simpa [one_div] using one_div_le_one_div_of_le (reciprocal_sum_pos b hb) hs

/-- Scaling the positive continuation energies strictly subscales the
harmonic Bellman value because each option has a constant unit cost. -/
theorem strict_subscale (x : ι→ℝ) (hx : ∀ i,0≤x i)
    (t : ℝ) (ht : 1<t) :
    harmonic (fun i=>1+t*x i)<t*harmonic (fun i=>1+x i) := by
  have ht0 : 0<t := by linarith
  let a : ι→ℝ := fun i=>1+x i
  let b : ι→ℝ := fun i=>1+t*x i
  have ha (i : ι) : 0<a i := by dsimp [a]; linarith [hx i]
  have hb (i : ι) : 0<b i := by
    dsimp [b]
    linarith [mul_nonneg ht0.le (hx i)]
  have hp := split_sum a ha
  have hcost := split_cost a ha
  have hh := split_optimal b (split a) hb hp
  have hneg (i : ι) : 0<(split a i)^2 := sq_pos_of_pos (split_pos a ha i)
  have hstrict : ∑ i,b i*(split a i)^2 < ∑ i,t*(a i*(split a i)^2) := by
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _=>by
      dsimp [a,b]
      nlinarith [mul_pos (sub_pos.mpr ht) (hneg i)])
  rw [←Finset.mul_sum,hcost] at hstrict
  exact hh.trans_lt hstrict

omit [Nonempty ι] in
theorem harmonic_const_one : harmonic (fun _ : ι=>(1:ℝ))=
    (Fintype.card ι : ℝ)⁻¹ := by
  simp [harmonic]

/-- Exact slack from one stationary harmonic split at a supersolution. -/
theorem stationary_slack (x : ι→ℝ) (hx : ∀ i,0≤x i) (U : ℝ)
    (hU : harmonic (fun i=>1+x i)≤U) :
    ∑ i,(split (fun j=>1+x j) i)^2*x i ≤
      U-∑ i,(split (fun j=>1+x j) i)^2 := by
  let a : ι→ℝ := fun i=>1+x i
  have ha (i : ι) : 0<a i := by dsimp [a]; linarith [hx i]
  have heq : ∑ i,a i*(split a i)^2 =
      (∑ i,(split a i)^2) + ∑ i,(split a i)^2*x i := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [a]
    ring
  have hh := split_cost a ha
  rw [heq] at hh
  change harmonic a≤U at hU
  change ∑ i,(split a i)^2*x i≤U-∑ i,(split a i)^2
  linarith

/-- One-step finite-horizon lower interpolation, the exact scalar
inequality used in the written convergence bound. -/
theorem affine_lower (x : ι→ℝ) (hx : ∀ i,0≤x i)
    (l : ℝ) (hl : 0≤l) (hl' : l≤1) :
    l*harmonic (fun i=>1+x i)+(1-l)*(Fintype.card ι : ℝ)⁻¹ ≤
      harmonic (fun i=>1+l*x i) := by
  let a : ι→ℝ := fun i=>1+x i
  let b : ι→ℝ := fun i=>1+l*x i
  have ha (i : ι) : 0<a i := by dsimp [a]; linarith [hx i]
  have hb (i : ι) : 0<b i := by
    dsimp [b]
    linarith [mul_nonneg hl (hx i)]
  let p := split b
  have hp : ∑ i,p i=1 := split_sum b hb
  have h1 := split_optimal a p ha hp
  have h2 := split_optimal (fun _ : ι=>(1:ℝ)) p (fun _=>by norm_num) hp
  rw [harmonic_const_one] at h2
  simp only [one_mul] at h2
  have heq : ∑ i,b i*(p i)^2 =
      l*(∑ i,a i*(p i)^2)+(1-l)*(∑ i,(p i)^2) := by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [a,b]
    ring
  have hcost := split_cost b hb
  change ∑ i,b i*(p i)^2=harmonic b at hcost
  rw [heq] at hcost
  change l*harmonic a+(1-l)*(Fintype.card ι:ℝ)⁻¹≤harmonic b
  calc
    _≤l*(∑ i,a i*(p i)^2)+(1-l)*(∑ i,(p i)^2) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 hl)
        (mul_le_mul_of_nonneg_left h2 (by linarith))
    _=harmonic b := hcost

end
end D5.S3.Geometry.Hyperideal.AsymptoticBoundary.CFMPFacePhaseEnergy
