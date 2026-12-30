/- GID: D5/S3/Combinatorics/Probability/CategoricalPositiveBoxConductor
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalPositiveBoxConductor
   mirror-E: none(waiver:positive-box-stripe-conductor)
   anchors: []
   utility: none
   digest: Actual positive box conductor by dense-open integer stripe selection in the intrinsic kernel chart. -/
import D5.S3.Combinatorics.Probability.CategoricalSmallDeterminantConductor
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

set_option autoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.CategoricalPositiveBoxConductor
open scoped BigOperators
open Set Matrix
open D5.S3.Combinatorics.Probability.CategoricalPrimitiveFacetDescent
open D5.S3.Combinatorics.Probability.CategoricalVertexDenominator
open D5.S3.Combinatorics.Probability.CategoricalStripeVertexGeometry
open D5.S3.Combinatorics.Probability.CategoricalSmallDeterminantConductor
open D5.S3.Combinatorics.Probability.FixedAlphabetMarkov

variable {I : Type*} {k : ℕ}

/-- Genuine strict box in the real kernel chart of a signed integral target. -/
def StrictBox (g : I→Fin k→ℤ) (z₀ U : I→ℤ) (x : Fin k→ℝ) : Prop :=
  ∀ i, 0<(z₀ i:ℝ)+rowFunctional g i x ∧ (z₀ i:ℝ)+rowFunctional g i x<(U i:ℝ)

private theorem nonzero_row_direction (g : I→Fin k→ℤ) (i : I) (h : g i≠0) :
    ∃ u : Fin k→ℝ,rowFunctional g i u≠0 := by
  classical
  have H : ∃ j,g i j≠0 := by by_contra! H; exact h (funext H)
  obtain ⟨j,hj⟩ := H
  let u : Fin k→ℝ := Pi.single j 1
  refine ⟨u,?_⟩
  change (∑ c,(g i c:ℝ)*u c)≠0
  have Hu : (∑ c,(g i c:ℝ)*u c)=(g i j:ℝ) := by simp [u,Pi.single_apply,mul_ite]
  rw [Hu]; exact_mod_cast hj

/-- The complement of one real level hyperplane of a nonzero literal integer
row is dense. Explicit perturbation along a nonzero row direction proves this. -/
theorem nonzero_row_level_avoid_dense (g : I→Fin k→ℤ) (i : I) (hi : g i≠0) (c : ℝ) :
    Dense {x : Fin k→ℝ | rowFunctional g i x≠c} := by
  classical
  apply dense_iff_inter_open.mpr
  intro O hO hne
  obtain ⟨x,hx⟩ := hne
  by_cases H : rowFunctional g i x=c
  · obtain ⟨u,hu⟩ := nonzero_row_direction g i hi
    let U : Set ℝ := {t | x+t • u∈O}
    have hU : IsOpen U := hO.preimage (by fun_prop : Continuous (fun t:ℝ=>x+t • u))
    have h0 : (0:ℝ)∈U := by simpa [U] using hx
    obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.mp hU 0 h0
    let t := e/2
    have ht : 0<t := by dsimp [t]; positivity
    have htU : t∈U := hball (by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.le]
      dsimp [t]; linarith)
    refine ⟨x+t • u,htU,?_⟩
    change rowFunctional g i (x+t • u)≠c
    rw [map_add,map_smul,smul_eq_mul,H]
    intro H'
    exact hu ((mul_eq_zero.mp (show t*rowFunctional g i u=0 by linarith)).resolve_left ht.ne')
  · exact ⟨x,hx,H⟩

/-- A finite collection of literal rows can be simultaneously perturbed
away from every integer level without leaving the positive strict box.
Retained zero rows are explicitly exempt. The existing Baire theorem
takes the countable intersection of the proved dense-open complements. -/
theorem strict_box_avoid_integer_hyperplanes [Fintype I]
    (g : I→Fin k→ℤ) (z₀ U : I→ℤ) (x : Fin k→ℝ) (hx : StrictBox g z₀ U x) :
    ∃ t : Fin k→ℝ, StrictBox g z₀ U t ∧ ∀ i, g i≠0→
      ∀ n : ℤ,rowFunctional g i t≠(n:ℝ) := by
  classical
  let K : I×ℤ→Set (Fin k→ℝ) := fun p => if g p.1=0 then univ else
    {t | rowFunctional g p.1 t≠(p.2:ℝ)}
  have hOpen : ∀ p, IsOpen (K p) := by
    intro p
    by_cases hi : g p.1=0
    · simp [K,hi]
    · simp only [K,ite_eq_right hi]
      exact isOpen_ne_fun (rowFunctional g p.1).continuous_of_finiteDimensional continuous_const
  have hDense : ∀ p,Dense (K p) := by
    intro p
    by_cases hi : g p.1=0
    · simp [K,hi]
    · simpa [K,hi] using nonzero_row_level_avoid_dense g p.1 hi (p.2:ℝ)
  have hAll : Dense (⋂ p,K p) := dense_iInter_of_isOpen hOpen hDense
  let B : Set (Fin k→ℝ) := ⋂ i, {t | 0<(z₀ i:ℝ)+rowFunctional g i t ∧
    (z₀ i:ℝ)+rowFunctional g i t<(U i:ℝ)}
  have hB : IsOpen B := isOpen_iInter_of_finite fun i => by
    have H : Continuous (fun t : Fin k→ℝ => (z₀ i:ℝ)+rowFunctional g i t) :=
      continuous_const.add (rowFunctional g i).continuous_of_finiteDimensional
    exact (isOpen_lt continuous_const H).inter (isOpen_lt H continuous_const)
  obtain ⟨t,htK,htB⟩ := hAll.exists_mem_open hB ⟨x,mem_iInter.mpr hx⟩
  refine ⟨t,mem_iInter.mp htB,?_⟩
  intro i hi n
  have H := mem_iInter.mp htK (i,n)
  simpa [K,hi] using H

/-- Construct the actual integral lower endpoints of a closed unit stripe
chamber contained in the positive box, by taking the floors at a perturbed
noninteger-level point. No arbitrary boundary feasibility is asserted. -/
theorem strict_box_contains_integer_stripe [Fintype I]
    (g : I→Fin k→ℤ) (z₀ U : I→ℤ) (x : Fin k→ℝ) (hx : StrictBox g z₀ U x) :
    ∃ l : I→ℤ, ∃ t : Fin k→ℝ, StrictStripe g l t ∧
      (∀ i,0≤z₀ i+l i) ∧ ∀ i,z₀ i+l i+1≤U i := by
  obtain ⟨t,ht,havoid⟩ := strict_box_avoid_integer_hyperplanes g z₀ U x hx
  let l := fun i => ⌊rowFunctional g i t⌋
  have hlo : ∀ i,(l i:ℝ)≤rowFunctional g i t := fun i => Int.floor_le _
  have hhi : ∀ i,rowFunctional g i t<(l i:ℝ)+1 := fun i => Int.lt_floor_add_one _
  refine ⟨l,t,⟨fun i=>⟨hlo i,(hhi i).le⟩,?_⟩,?_,?_⟩
  · intro i hi
    exact ⟨lt_of_le_of_ne (hlo i) (Ne.symm (havoid i hi (l i))),hhi i⟩
  · intro i
    have H : -(z₀ i:ℝ)≤rowFunctional g i t := by linarith [(ht i).1]
    have H' : -z₀ i≤l i := Int.le_floor.mpr (by simpa using H)
    omega
  · intro i
    have H : rowFunctional g i t<(U i:ℝ)-(z₀ i:ℝ) := by linarith [(ht i).2]
    have H' : l i<U i-z₀ i := Int.floor_lt.mpr (by simpa using H)
    omega

/-- The complete positive-box conductor in the intrinsic integer kernel chart.
Only a strict real box witness, actual integral row generation and the
full-minor bound are required; no stripe, geometric or arithmetic hypothesis. -/
theorem positive_box_kernel_grid [Fintype I]
    (g : I→Fin k→ℤ) (z₀ U : I→ℤ) (D : ℕ) (hD1 : 1≤D)
    (hspan : ∀ v : Fin k→ℤ,∃ w : I→ℤ,∀ j,(∑ i,w i*g i j)=v j)
    (hD : ∀ f : Fin k→I,(Matrix.of (fun i j => g (f i) j) :
      Matrix (Fin k) (Fin k) ℤ).det.natAbs≤D)
    (x : Fin k→ℝ) (hx : StrictBox g z₀ U x) (m : ℤ) (hm : positiveConductor D≤m) :
    ∃ q : Fin k→ℤ, ∀ i,0≤actualGridTable g z₀ m q i ∧
      actualGridTable g z₀ m q i≤m*U i := by
  obtain ⟨l,t,ht,hlo,hhi⟩ := strict_box_contains_integer_stripe g z₀ U x hx
  obtain ⟨q,hq⟩ := all_intrinsic_determinant_stripe g l D hD1 hspan hD t ht m hm
  have hm0 : 0≤m := le_trans (by norm_num : (0:ℤ)≤1) ((le_max_left _ _).trans hm)
  refine ⟨q,fun i=>?_⟩
  have H := hq i
  unfold actualGridTable
  constructor
  · nlinarith [mul_nonneg hm0 (hlo i),H.1]
  · nlinarith [mul_le_mul_of_nonneg_left (hhi i) hm0,H.2]

/-- Actual strictly positive categorical box conductor with all literal
dependent marginals, at every determinant and every dimension. -/
theorem actual_positive_box_marginal_conductor [Fintype I] {C : Type*}
    {A : C→Type*} [∀ c,DecidableEq (A c)] (lab : ∀ c,I→A c)
    (g : I→Fin k→ℤ) (z₀ U : I→ℤ) (D : ℕ) (hD1 : 1≤D)
    (hspan : ∀ v : Fin k→ℤ,∃ w : I→ℤ,∀ j,(∑ i,w i*g i j)=v j)
    (hD : ∀ f : Fin k→I,(Matrix.of (fun i j => g (f i) j) :
      Matrix (Fin k) (Fin k) ℤ).det.natAbs≤D)
    (hker : ∀ c a v,marginal (lab c) (fun i=>g i a) v=0)
    (x : Fin k→ℝ) (hx : StrictBox g z₀ U x) (m : ℤ) (hm : positiveConductor D≤m) :
    ∃ z : I→ℤ, (∀ i,0≤z i ∧ z i≤m*U i) ∧
      ∀ c v,marginal (lab c) z v=m*marginal (lab c) z₀ v := by
  obtain ⟨q,hq⟩ := positive_box_kernel_grid g z₀ U D hD1 hspan hD x hx m hm
  exact ⟨actualGridTable g z₀ m q,hq,fun c v=>
    actualGridTable_marginal (lab c) g z₀ m q v (fun a=>hker c a v)⟩

#print axioms nonzero_row_level_avoid_dense
#print axioms strict_box_avoid_integer_hyperplanes
#print axioms strict_box_contains_integer_stripe
#print axioms positive_box_kernel_grid
#print axioms actual_positive_box_marginal_conductor
end D5.S3.Combinatorics.Probability.CategoricalPositiveBoxConductor
