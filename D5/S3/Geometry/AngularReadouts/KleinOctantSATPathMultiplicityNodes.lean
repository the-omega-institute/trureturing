/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPathMultiplicityNodes
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPathMultiplicityNodes
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The positive witness multiplicities of an m-path network lie in an explicit quadratic set of small integers. Repeating each path t times raises every multiplicity to its t-th power. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSharedPathProduct

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPathMultiplicityNodes
open Finset KleinOctantSATSharedAxisFaces KleinOctantSATSharedPathProduct
set_option autoImplicit false

def nodes (m : ℕ) : Finset ℕ :=
  univ.image fun p : Fin (m+1) × Fin (m+1) => 2^p.1.val * 3^p.2.val

theorem card_nodes (m : ℕ) : (nodes m).card ≤ (m+1)^2 := by
  simpa [nodes, sq] using (card_image_le (s := (univ : Finset (Fin (m+1) × Fin (m+1))))
    (f := fun p => (2:ℕ)^p.1.val * 3^p.2.val))

theorem node_bounds {m r : ℕ} (h : r ∈ nodes m) : 0 < r ∧ r ≤ 6^m := by
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp h
  constructor
  · positivity
  · rw [show (6:ℕ)=2*3 by decide, mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))

variable {V E : Type} [Fintype E] (d : E → V × V) (σ : E → Equiv.Perm Axis)

theorem multiplicity_mem (a : V → Axis) (h : multiplicity d σ a ≠ 0) :
    multiplicity d σ a ∈ nodes (Fintype.card E) := by
  classical
  let f := fun e => KleinOctantSATPairedListPath.counts ((σ e).symm (a (d e).1)) ((σ e).symm (a (d e).2))
  let u := fun e => if f e = 2 then 1 else 0
  let v := fun e => if f e = 3 then 1 else 0
  have nz : ∀ e, f e ≠ 0 := fun e he => h (Finset.prod_eq_zero (mem_univ e) he)
  have factor (e : E) : f e = 2^(u e) * 3^(v e) := by
    have small (x y : Axis) : KleinOctantSATPairedListPath.counts x y ≤ 3 := by
      fin_cases x <;> fin_cases y <;> decide
    have le : f e ≤ 3 := small _ _
    have ne := nz e
    rcases (show f e = 1 ∨ f e = 2 ∨ f e = 3 by omega) with he|he|he <;> simp [u,v,he]
  have sum_bound (b : E → ℕ) (hb : ∀ e, b e ≤ 1) : (∑ e,b e) ≤ Fintype.card E := by
    simpa using sum_le_sum (s := univ) (fun e _ => hb e)
  have hu := sum_bound u (by intro e; simp [u]; split <;> decide)
  have hv := sum_bound v (by intro e; simp [v]; split <;> decide)
  apply mem_image.mpr
  refine ⟨(⟨_,Nat.lt_succ_of_le hu⟩,⟨_,Nat.lt_succ_of_le hv⟩),mem_univ _,?_⟩
  change 2^(∑ e,u e) * 3^(∑ e,v e) = ∏ e,f e
  rw [←prod_pow_eq_pow_sum, ←prod_pow_eq_pow_sum, ←prod_mul_distrib]
  exact prod_congr rfl fun e _ => (factor e).symm

def repeatPorts (t : ℕ) (i : E × Fin t) := d i.1
def repeatOrient (t : ℕ) (i : E × Fin t) := σ i.1

theorem repeat_multiplicity (t : ℕ) (a : V → Axis) :
    multiplicity (repeatPorts d t) (repeatOrient σ t) a = (multiplicity d σ a)^t := by
  unfold KleinOctantSATSharedPathProduct.multiplicity
  rw [Fintype.prod_prod_type, ←Finset.prod_pow]
  apply prod_congr rfl
  intro e _
  simp [repeatPorts, repeatOrient]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPathMultiplicityNodes
