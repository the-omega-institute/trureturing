/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/FiniteCoverLocality
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/FiniteCoverLocality
   mirror-E: none(waiver:finite-owner-incidence-locality)
   anchors: []
   utility: none
   digest: Occurrence-degree weighting, sheet-permutation star equivalence and finite sparse residual locality. -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open scoped BigOperators
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.FiniteCoverLocality
noncomputable section
variable {E O : Type*} [Fintype E] [DecidableEq E] [Fintype O]
def deg (owner : O→E) (e:E) : ℕ := (Finset.univ.filter fun o => owner o=e).card
theorem incidence_weighted_square (owner : O→E) (x : E→ℝ) :
 (∑ o, (x (owner o))^2) = ∑ e, (deg owner e:ℝ)*(x e)^2 := by
 rw [← Finset.sum_fiberwise Finset.univ owner (fun o => (x (owner o))^2)]
 apply Finset.sum_congr rfl
 intro e _
 calc
   (∑ o ∈ Finset.univ.filter (fun o => owner o=e), (x (owner o))^2)
     = ∑ o ∈ Finset.univ.filter (fun o => owner o=e), (x e)^2 := by
       apply Finset.sum_congr rfl
       intro o ho
       rw [(Finset.mem_filter.mp ho).2]
   _ = _ := by simp [deg,nsmul_eq_mul]

def act (K : E→E→ℝ) (x:E→ℝ) (i:E) := ∑ j, K i j*x j
def away (R:E→E→Prop) (S:Set E) : Nat→E→Prop
 | 0, _ => True
 | n+1,i => i ∉ S ∧ ∀ j, R i j → away R S n j

def iter (K:E→E→ℝ) (x:E→ℝ) : Nat→E→ℝ
 | 0 => x
 | n+1 => act K (iter K x n)
theorem act_bound (K:E→E→ℝ) (x:E→ℝ) (q C:ℝ) (hq:0≤q) (hC:0≤C)
 (hrow:∀ i, (∑ j, |K i j|)≤q) (hx:∀ j, |x j|≤C) (i:E) :
 |act K x i|≤q*C := by
 unfold act
 calc
   _ ≤ ∑ j, |K i j*x j| := Finset.abs_sum_le_sum_abs _ _
   _ ≤ ∑ j, |K i j| * C := by
     apply Finset.sum_le_sum
     intro j _
     rw [abs_mul]
     exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
   _ = (∑ j, |K i j|)*C := by rw [Finset.sum_mul]
   _ ≤ q*C := mul_le_mul_of_nonneg_right (hrow i) hC
theorem iter_bound (K:E→E→ℝ) (x:E→ℝ) (q C:ℝ) (hq:0≤q) (hC:0≤C)
 (hrow:∀ i, (∑ j, |K i j|)≤q) (hx:∀ j, |x j|≤C) (n:Nat) (i:E) :
 |iter K x n i|≤q^n*C := by
 induction n generalizing i with
 | zero => simpa [iter] using hx i
 | succ n ih =>
   have h := act_bound K (iter K x n) q (q^n*C) hq (by positivity) hrow ih i
   simpa [iter,pow_succ',mul_assoc] using h
theorem locality (R:E→E→Prop) (S:Set E) (K:E→E→ℝ) (x b:E→ℝ)
 (sparse:∀ i j, ¬ R i j → K i j=0) (source:∀ i, i∉S → b i=0)
 (equation:∀ i, x i=b i+act K x i) (n:Nat) (i:E) (h:away R S n i) :
 x i=iter K x n i := by
 induction n generalizing i with
 | zero => rfl
 | succ n ih =>
   change i ∉ S ∧ ∀ j,R i j → away R S n j at h
   rw [equation i,source i h.1,zero_add]
   change (∑ j, K i j*x j)=(∑ j,K i j*iter K x n j)
   classical
   apply Finset.sum_congr rfl
   intro j _
   by_cases hj:R i j
   · rw [ih j (h.2 j hj)]
   · simp [sparse i j hj]
theorem residual_locality_bound [Nonempty E] (R:E→E→Prop) (S:Set E)
 (K:E→E→ℝ) (x b:E→ℝ) (q B:ℝ) (hq:0≤q) (hq1:q<1) (hB:0≤B)
 (hrow:∀ i, (∑ j, |K i j|)≤q) (hb:∀ i, |b i|≤B)
 (sparse:∀ i j, ¬ R i j → K i j=0) (source:∀ i, i∉S → b i=0)
 (equation:∀ i, x i=b i+act K x i) (n:Nat) (i:E) (h:away R S n i) :
 |x i|≤q^n*(B/(1-q)) := by
 obtain ⟨v,_,hv⟩ := Finset.exists_max_image (Finset.univ:Finset E) (fun e=>|x e|) Finset.univ_nonempty
 have hmax : ∀ j, |x j|≤|x v| := fun j => hv j (Finset.mem_univ _)
 have hact := act_bound K x q |x v| hq (abs_nonneg _) hrow hmax v
 have hz : |x v|≤B+q*|x v| := by
   calc
     |x v| = |b v+act K x v| := congrArg abs (equation v)
     _ ≤ |b v|+|act K x v| := abs_add_le _ _
     _ ≤ _ := add_le_add (hb v) hact
 have hden : 0<1-q := by linarith
 have hc : |x v| ≤ B/(1-q) := (le_div_iff₀ hden).mpr (by nlinarith only [hz])
 have hx : ∀ j, |x j|≤B/(1-q) := fun j => (hmax j).trans hc
 rw [locality R S K x b sparse source equation n i h]
 exact iter_bound K x q _ hq (by positivity) hrow hx n i
#print axioms incidence_weighted_square
#print axioms residual_locality_bound
end
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.FiniteCoverLocality

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.FiniteCoverLocality
variable {O E I : Type*} [DecidableEq E] [DecidableEq I]
def liftedOwner (owner : O→E) (σ : O→I≃I) (x:O×I) : E×I :=
 (owner x.1,σ x.1 x.2)
def fibreEquiv (owner:O→E) (σ:O→I≃I) (e:E) (i:I) :
 {x : O×I // liftedOwner owner σ x=(e,i)} ≃ {o : O // owner o=e} where
 toFun x := ⟨x.val.1, congrArg Prod.fst x.property⟩
 invFun o := ⟨(o.val,(σ o.val).symm i), by simp [liftedOwner,o.property]⟩
 left_inv x := by
   apply Subtype.ext
   apply Prod.ext
   · rfl
   · have h := congrArg Prod.snd x.property
     change (σ x.val.1) x.val.2 = i at h
     change (σ x.val.1).symm i=x.val.2
     exact (congrArg (σ x.val.1).symm h).symm.trans (Equiv.symm_apply_apply _ _)
 right_inv _ := rfl
theorem cone_star_lift [Fintype O] [Fintype I] [DecidableEq O]
 (owner:O→E) (σ:O→I≃I) (e:E) (i:I) (angle:O→ℝ) :
 (∑ x : {x : O×I // liftedOwner owner σ x=(e,i)}, angle x.val.1)
 = ∑ o : {o : O // owner o=e}, angle o.val := by
 apply Fintype.sum_equiv (fibreEquiv owner σ e i)
 intro x
 rfl
#print axioms fibreEquiv
#print axioms cone_star_lift
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.FiniteCoverLocality
