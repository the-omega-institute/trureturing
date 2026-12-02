/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/L1JungGap/ShoreReduction
   generality: G
   mirror-B: none(waiver:covered-by-l1-jung-exact-and-cube-gap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Large radius forces balanced shores or a covered family of small shores. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.L1JungGap.ContactReduction

/-! # Shore cardinalities and orientations of contact families -/

namespace SimpleGraph.L1JungGap

open LpHullGap (CoordinateSpace cubeSign signDot)
open scoped BigOperators

noncomputable section

variable {d n : ℕ} {R : ℝ}

private def flipSign (b e : Bool) : Bool := if e then b else !b

private theorem flipSign_eq (b e : Bool) :
    cubeSign (flipSign b e) = cubeSign e * cubeSign b := by
  cases b <;> cases e <;> norm_num [flipSign, cubeSign]

private theorem cubeSign_mul_self (b : Bool) : cubeSign b * cubeSign b = 1 := by
  cases b <;> norm_num [cubeSign]

namespace Contacts

variable (C : Contacts d n R)

def shore (k : Fin d) (b : Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => C.sign i k = b

theorem shore_card_add (k : Fin d) :
    (C.shore k true).card + (C.shore k false).card = n := by
  have hdis : Disjoint (C.shore k true) (C.shore k false) := by
    apply Finset.disjoint_left.mpr
    simp [shore]
  have hall : C.shore k true ∪ C.shore k false = Finset.univ := by
    ext i
    simp only [shore, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases C.sign i k <;> simp
  rw [← Finset.card_union_of_disjoint hdis, hall]
  simp

theorem shore_card_ge {h : ℕ} (hh : ((h : ℝ) - 1) * (1 - R) < 1 / 2)
    (hn : 0 < n) (k : Fin d) (b : Bool) : h ≤ (C.shore k b).card := by
  have hpos : 0 ≤ 1 - R :=
    (C.weight_pos (⟨0, hn⟩ : Fin n)).le.trans (C.weight_le_deficit _)
  by_contra! hsmall
  have hreal : ((C.shore k b).card : ℝ) ≤ (h : ℝ) - 1 := by
    have ht : (C.shore k b).card + 1 ≤ h := by omega
    have ht' : ((C.shore k b).card : ℝ) + 1 ≤ h := by exact_mod_cast ht
    linarith
  have hsum : 1 / 2 ≤ ((C.shore k b).card : ℝ) * (1 - R) := calc
    1 / 2 = ∑ i ∈ C.shore k b, C.weight i := (C.shore_weight k b).symm
    _ ≤ ∑ _i ∈ C.shore k b, (1 - R) :=
      Finset.sum_le_sum fun i _ => C.weight_le_deficit i
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  exact (hsum.trans (mul_le_mul_of_nonneg_right hreal hpos)).not_gt hh

theorem signs_injective : Function.Injective C.sign := by
  intro i j h
  exact C.independent.injective (congrArg signVector h)

set_option maxHeartbeats 800000 in
/-- Reversing selected coordinates preserves the contact data and lets one
choose the positive shore independently in every coordinate. -/
def orient (e : Fin d → Bool) : Contacts d n R where
  site i := WithLp.toLp (ENNReal.ofReal (1 : ℝ)) fun k => cubeSign (e k) * C.site i k
  sign i k := flipSign (C.sign i k) (e k)
  weight := C.weight
  independent := by
    let E := CoordinateSpace 1 d
    let M : E →ₗ[ℝ] E :=
      (WithLp.linearEquiv (ENNReal.ofReal (1 : ℝ)) ℝ (Fin d → ℝ)).symm.toLinearMap.comp
        ((LinearMap.pi fun k => cubeSign (e k) • LinearMap.proj k).comp
          (WithLp.linearEquiv (ENNReal.ofReal (1 : ℝ)) ℝ (Fin d → ℝ)).toLinearMap)
    have hM (x : E) (k : Fin d) : M x k = cubeSign (e k) * x k := rfl
    have hinj : Function.Injective M := by
      intro x y h
      ext k
      have hk : M x k = M y k := congrArg (fun z : E => z k) h
      rw [hM, hM] at hk
      cases he : e k <;> simpa [he, cubeSign] using hk
    have hfun : (fun i => signVector (fun k => flipSign (C.sign i k) (e k))) =
        M ∘ (signVector ∘ C.sign) := by
      funext i
      ext k
      change cubeSign (flipSign (C.sign i k) (e k)) = M (signVector (C.sign i)) k
      rw [flipSign_eq, hM]
      rfl
    change AffineIndependent ℝ (fun i => signVector (fun k => flipSign (C.sign i k) (e k)))
    rw [hfun]
    exact C.independent.map' M.toAffineMap hinj
  weight_pos := C.weight_pos
  weight_sum := C.weight_sum
  balance k := by
    simp_rw [flipSign_eq, mul_left_comm (C.weight _), ← Finset.mul_sum, C.balance, mul_zero]
  active i := by
    unfold signDot
    simp_rw [flipSign_eq]
    convert C.active i using 1
    apply Finset.sum_congr rfl
    intro k _
    change (cubeSign (e k) * cubeSign (C.sign i k)) * (cubeSign (e k) * C.site i k) =
      cubeSign (C.sign i k) * C.site i k
    calc
      _ = (cubeSign (e k) * cubeSign (e k)) * (cubeSign (C.sign i k) * C.site i k) := by ring
      _ = _ := by rw [cubeSign_mul_self, one_mul]
  fits i := by
    have hnorm (x : CoordinateSpace 1 d) : ‖x‖ = ∑ k, |x k| := by
      simpa only [Real.rpow_one] using LpHullGap.coordinate_norm_rpow (p := 1) (by norm_num) x
    refine (le_of_eq ?_).trans (C.fits i)
    rw [hnorm, hnorm]
    apply Finset.sum_congr rfl
    intro k _
    change |cubeSign (e k) * C.site i k| = _
    cases e k <;> simp [cubeSign]
  diameter i j := by
    have hnorm (x : CoordinateSpace 1 d) : ‖x‖ = ∑ k, |x k| := by
      simpa only [Real.rpow_one] using LpHullGap.coordinate_norm_rpow (p := 1) (by norm_num) x
    refine (le_of_eq ?_).trans (C.diameter i j)
    rw [hnorm, hnorm]
    apply Finset.sum_congr rfl
    intro k _
    change |cubeSign (e k) * C.site i k - cubeSign (e k) * C.site j k| =
      |C.site i k - C.site j k|
    rw [← mul_sub, abs_mul]
    cases e k <;> simp [cubeSign]

theorem shore_orient_true (e : Fin d → Bool) (k : Fin d) :
    (C.orient e).shore k true = C.shore k (e k) := by
  ext i
  simp only [shore, Finset.mem_filter, Finset.mem_univ, true_and]
  change flipSign (C.sign i k) (e k) = true ↔ C.sign i k = e k
  cases e k <;> cases C.sign i k <;> decide

/-- If each shore has at least `h` labels and the family has `2h+1` labels,
its coordinates can be reversed so that all positive shores have size `h`. -/
theorem exists_small_positive_shores {h : ℕ} (hn : n = 2 * h + 1)
    (hshore : ∀ k b, h ≤ (C.shore k b).card) :
    ∃ C' : Contacts d n R, ∀ k, (C'.shore k true).card = h := by
  classical
  let e (k : Fin d) : Bool := decide ((C.shore k true).card = h)
  refine ⟨C.orient e, fun k => ?_⟩
  rw [shore_orient_true]
  have hadd := C.shore_card_add k
  have ht := hshore k true
  have hf := hshore k false
  by_cases he : (C.shore k true).card = h
  · simp [e, he]
  · have hf' : (C.shore k false).card = h := by omega
    simpa [e, he] using hf'

/-- The deficits are nonnegative, with the same total on every small shore. -/
theorem shore_deficit_sum {h : ℕ} (k : Fin d) (b : Bool)
    (hk : (C.shore k b).card = h) :
    ∑ i ∈ C.shore k b, ((1 - R) - C.weight i) = (h : ℝ) * (1 - R) - 1 / 2 := by
  have hw := C.shore_weight k b
  change ∑ i ∈ C.shore k b, C.weight i = 1 / 2 at hw
  rw [Finset.sum_sub_distrib, hw, Finset.sum_const, hk, nsmul_eq_mul]

end Contacts

end
end SimpleGraph.L1JungGap
