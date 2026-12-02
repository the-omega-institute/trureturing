/- GID: D5/S3/TotalVariation/SharedHeightAgreement
   generality: G
   mirror-B: D5/B/S3/TotalVariation/SharedHeightAgreement
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Partial sharing of a latent height factors each agreement moment into two height averages; those products reconstruct every joint outcome. -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

noncomputable section
open Finset
namespace D5.S3.TotalVariation.SharedHeightAgreement

variable {I H K : Type*} [Fintype I] [Fintype H] [Fintype K] [DecidableEq I]

/-- False is disagreement and true is agreement. -/
def bitSign (x : Bool) : ℝ := if x then 1 else -1

/-- Binary sign masses at a given mean. -/
def signMass (x : Bool) (a : ℝ) : ℝ := (1+bitSign x*a)/2

/-- Sum the two independent sign-coin outcomes with the indicated agreement flag. -/
def agreePair (o : Bool) (a b : ℝ) : ℝ :=
  ∑ s : Bool, signMass s a * signMass (if o then s else !s) b

private theorem pair_mass (o : Bool) (a b : ℝ) :
    agreePair o a b=(1+bitSign o*(a*b))/2 := by
  cases o <;> simp [agreePair,signMass,bitSign] <;> ring

/-- Independent heights have weights w and v. At gates in M, both signs sample h. -/
def agreementLaw (w : H → ℝ) (v : K → ℝ) (a : I → H → ℝ)
    (b : I → K → ℝ) (M : Finset I) (o : I → Bool) : ℝ :=
  ∑ h, ∑ k, w h * v k * ∏ i, agreePair (o i) (a i h) (if i∈M then a i h else b i k)

/-- Walsh character of an agreement word, indexed by its active gates. -/
def character (S : Finset I) (o : I → Bool) : ℝ := ∏ i ∈ S, bitSign (o i)

def walsh (S : Finset I) (law : (I → Bool) → ℝ) : ℝ :=
  ∑ o, character S o * law o

/-- Product of the gate means at one fixed latent height. -/
def gateProduct {Z : Type*} (a : I → Z → ℝ) (S : Finset I) (h : Z) : ℝ := ∏ i ∈ S, a i h

private theorem extend_product (S : Finset I) (f : I → ℝ) :
    (∏ i, if i∈S then f i else 1) = ∏ i ∈ S, f i := by
  rw [←Finset.prod_filter]
  simp

private theorem conditional_moment (S : Finset I) (x y : I → ℝ) :
    (∑ o : I → Bool, character S o * ∏ i, agreePair (o i) (x i) (y i)) =
      ∏ i ∈ S, x i*y i := by
  let f (i : I) (s : Bool) := (if i∈S then bitSign s else 1) * agreePair s (x i) (y i)
  have factor (o : I → Bool) : character S o * (∏ i, agreePair (o i) (x i) (y i)) =
      ∏ i, f i (o i) := by
    simp only [f,Finset.prod_mul_distrib,extend_product,character]
  have one (i : I) : (∑ s : Bool, f i s) = if i∈S then x i*y i else 1 := by
    by_cases hi : i∈S <;> simp [f,pair_mass,bitSign,hi] <;> ring
  simp_rw [factor]
  rw [←Fintype.prod_sum f]
  simp_rw [one]
  exact extend_product _ _

omit [Fintype I] [Fintype H] [Fintype K] in
private theorem split_gates (a : I → H → ℝ) (b : I → K → ℝ) (S M : Finset I) (h : H) (k : K) :
    (∏ i ∈ S, a i h*(if i∈M then a i h else b i k)) =
      gateProduct a S h * gateProduct a (S∩M) h * gateProduct b (S\M) k := by
  rw [Finset.prod_mul_distrib,mul_assoc]
  congr 1
  have split : S∩M ∪ (S\M) = S := by ext i; simp; tauto
  have dis : Disjoint (S∩M) (S\M) := by
    apply disjoint_left.mpr; intro i hi hj
    exact (mem_sdiff.mp hj).2 (mem_inter.mp hi).2
  conv_lhs => rw [←split,Finset.prod_union dis]
  simp only [gateProduct]
  congr 1
  · apply prod_congr rfl; intro i hi; simp [(mem_inter.mp hi).2]
  · apply prod_congr rfl; intro i hi; simp [(mem_sdiff.mp hi).2]

/-- Every observed Walsh moment is a product of two independent height averages.
The first height occurs twice on the reused subset. -/
theorem agreement_walsh_moments (w : H → ℝ) (v : K → ℝ) (a : I → H → ℝ)
    (b : I → K → ℝ) (M S : Finset I) :
    walsh S (agreementLaw w v a b M) =
      (∑ h, w h * (gateProduct a S h * gateProduct a (S∩M) h)) *
      (∑ k, v k * gateProduct b (S\M) k) := by
  unfold walsh agreementLaw
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (univ : Finset (I → Bool))) (t := (univ : Finset K))]
  conv_rhs =>
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
  apply sum_congr rfl; intro h _
  apply sum_congr rfl; intro k _
  let y i := if i∈M then a i h else b i k
  calc (∑ o : I → Bool, character S o * (w h*v k*∏ i, agreePair (o i) (a i h) (y i))) =
        w h*v k * (∑ o : I → Bool, character S o * ∏ i, agreePair (o i) (a i h) (y i)) := by
         rw [Finset.mul_sum]; apply sum_congr rfl; intro o _; ring
       _ = _ := by rw [conditional_moment]; dsimp [y]; rw [split_gates]; ring

omit [DecidableEq I] in
private theorem character_kernel (o u : I → Bool) :
    (∑ S : Finset I, character S o * character S u) =
      if o=u then (2:ℝ)^Fintype.card I else 0 := by
  classical
  let f (i : I) := bitSign (o i)*bitSign (u i)
  have product (S : Finset I) : character S o*character S u=∏ i ∈ S,f i := by
    simp [f,character,Finset.prod_mul_distrib]
  simp_rw [product]
  have poly : (∏ i, (1+f i)) = ∑ S : Finset I, ∏ i ∈ S, f i := by
    simpa [add_comm] using Finset.prod_one_add (s := (univ : Finset I)) (f := f)
  rw [←poly]
  by_cases h : o=u
  · subst u
    have point (i : I) : 1+f i=2 := by cases h : o i <;> norm_num [f,bitSign,h]
    simp [point]
  · have diff : ∃ i, o i ≠ u i := by
      by_contra! same
      exact h (funext same)
    obtain ⟨i,hi⟩ := diff
    have zero : 1+f i=0 := by
      cases ha : o i <;> cases hb : u i <;> simp_all [f,bitSign]
    simp only [h,ite_false]
    exact Finset.prod_eq_zero (f := fun i => 1+f i) (mem_univ i) zero

private theorem recover (law : (I → Bool) → ℝ) (o : I → Bool) :
    (2:ℝ)^Fintype.card I * law o = ∑ S, character S o * walsh S law := by
  classical
  unfold walsh
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  have inside (u : I → Bool) : (∑ S, character S o * (character S u * law u)) =
      (if o=u then (2:ℝ)^Fintype.card I else 0)*law u := by
    simp_rw [←mul_assoc,←sum_mul,character_kernel]
  simp_rw [inside]
  simp [ite_mul]

/-- Every cell of the joint agreement table follows from the partial-reuse averages.
There is no independence assumption on the gate means evaluated at the same height. -/
theorem agreement_cell_reconstruction (w : H → ℝ) (v : K → ℝ) (a : I → H → ℝ)
    (b : I → K → ℝ) (M : Finset I) (o : I → Bool) :
    (2:ℝ)^Fintype.card I * agreementLaw w v a b M o =
      ∑ S : Finset I, character S o *
        ((∑ h, w h*(gateProduct a S h*gateProduct a (S∩M) h)) *
         (∑ k, v k*gateProduct b (S\M) k)) := by
  rw [recover]
  simp_rw [agreement_walsh_moments]

end D5.S3.TotalVariation.SharedHeightAgreement
