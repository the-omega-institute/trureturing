/- GID: D5/S3/VertexAlgebra/StateField/SkewSymmetry
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/SkewSymmetry
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: All-state skew symmetry and supported formal translation reversal. -/

import D5.S3.VertexAlgebra.LatticeActualVertexAlgebra
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Algebra.BigOperators.Intervals

/-! Classical skew symmetry, in the normalized mode convention a_n z^(-n-1).
Sources: Matsuo--Nagatomo, hep-th/9706118; Bakalov--Kac, math/0402315.
The actual-field Borcherds suppliers retain Scott Carnahan's attribution.
No nilpotence of translation, homogeneous-state hypothesis or sewing law is used.
proof_shape: creation_coeff, skew_symmetry: content
escape_witness: Induction from vacuum covariance gives every divided translation
coefficient. The p=-1,q=0 Borcherds specialization then collapses its two right
branches and identifies every signed mode with the supported reversal convolution.
admission_basis: escape-witness
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.VertexAlgebra.StateField.SkewSymmetry
open LatticeActualVertexAlgebra
open StateFieldResidueReconstruction (integerBinomial epsilon)
open scoped VertexOperator
noncomputable section
universe u
variable {V : Type u} [AddCommGroup V] [Module ℂ V]

/-- Every vacuum coefficient is a divided power of translation. -/
theorem creation_coeff (A : StateFieldVertexAlgebra V) (v : V) (j : ℕ) :
    ((A.stateField v)[[-(j : ℤ)-1]]) A.vacuum =
      (j.factorial : ℂ)⁻¹ • (A.translation ^ j) v := by
  induction j with
  | zero => simpa using A.creation v
  | succ j ih =>
    have law := congrArg (fun f : Module.End ℂ V => f A.vacuum)
      (A.covariance v (-(j : ℤ)-1))
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
      A.translation_vacuum,
      map_zero, sub_zero, ih, map_smul] at law
    have hcast : (-((-(j : ℤ)-1 : ℤ) : ℂ)) = ((j+1 : ℕ) : ℂ) := by push_cast; ring
    rw [hcast] at law
    have hn : ((j+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have h := congrArg (fun w : V => (((j+1 : ℕ) : ℂ)⁻¹) • w) law
    simp only [smul_smul, inv_mul_cancel₀ hn, one_smul] at h
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev]
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ, pow_succ',
      Module.End.mul_apply, Nat.cast_add, Nat.cast_one, mul_comm,
      show -(j : ℤ)-1-1 = -((j+1 : ℕ) : ℤ)-1 by omega] using h.symm

/-- The coefficient convolution for exp(zT) s(-z). -/
def reversalTerm (T : Module.End ℂ V) (s : HahnSeries ℤ V) (k : ℤ) (j : ℕ) : V :=
  (((-1 : ℂ) ^ (k-(j : ℤ))) / (j.factorial : ℂ)) •
    (T ^ j) (s.coeff (k-(j : ℤ)))

/-- Lower support of s makes each translation convolution finite. -/
theorem reversal_finite (T : Module.End ℂ V) (s : HahnSeries ℤ V) (k : ℤ) :
    Function.HasFiniteSupport (reversalTerm T s k) := by
  refine BddAbove.finite (bddAbove_def.mpr ?_)
  refine ⟨(k-s.order).toNat, ?_⟩
  intro j hj
  contrapose! hj
  have hz : s.coeff (k-(j : ℤ)) = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  simp [reversalTerm, hz]

/-- The convolution preserves the lower support bound; it is a formal series. -/
theorem reversal_bounded (T : Module.End ℂ V) (s : HahnSeries ℤ V) :
    BddBelow (Function.support (fun k : ℤ => ∑ᶠ j : ℕ, reversalTerm T s k j)) := by
  refine ⟨s.order, ?_⟩
  intro k hk
  by_contra h
  have hz : (∑ᶠ j : ℕ, reversalTerm T s k j) = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro j
    have hc : s.coeff (k-(j : ℤ)) = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    simp [reversalTerm, hc]
  exact hk hz

/-- Statewise formal exponential reversal, without numerical operator exponentiation. -/
def reversal (T : Module.End ℂ V) (s : HahnSeries ℤ V) : HahnSeries ℤ V :=
  HahnSeries.ofSuppBddBelow (fun k => ∑ᶠ j : ℕ, reversalTerm T s k j)
    (reversal_bounded T s)

/-- The bound applies before either row or diagonal cancellation. -/
private theorem reversal_joint_bound (T : Module.End ℂ V) (s : HahnSeries ℤ V)
    (k : ℤ) (j l : ℕ)
    (h : (((-1 : ℂ) ^ (k - (j : ℤ))) / (j.factorial : ℂ)) •
      (T ^ j) (reversalTerm T s (k - (j : ℤ)) l) ≠ 0) :
    (j : ℤ) + (l : ℤ) ≤ k-s.order := by
  by_contra! hn
  have hz : s.coeff (k-(j : ℤ)-(l : ℤ)) = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  exact h (by simp [reversalTerm, hz])

/-- Scalar inverse convolution, supplied by the formal power-series exponential. -/
private theorem reversal_scalar_convolution (n : ℕ) :
    (∑ j ∈ Finset.range (n+1),
      (-1 : ℂ)^(n-j) / ((j.factorial : ℂ) * ((n-j).factorial : ℂ))) =
      if n = 0 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff n)
    (PowerSeries.exp_mul_exp_neg_eq_one (A := ℂ))
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa [PowerSeries.evalNegHom, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, PowerSeries.coeff_one, div_eq_mul_inv,
    mul_comm, mul_left_comm, mul_assoc] using h

/-- Formal exponential reversal is an involution on every lower-bounded series. -/
theorem reversal_involutive (T : Module.End ℂ V) (s : HahnSeries ℤ V) :
    reversal T (reversal T s) = s := by
  classical
  apply HahnSeries.ext
  funext k
  let N : ℕ := (k-s.order).toNat+1
  let F : ℕ → ℕ → V := fun j l =>
    (((-1 : ℂ) ^ (k-(j : ℤ))) / (j.factorial : ℂ)) •
      (T ^ j) (reversalTerm T s (k-(j : ℤ)) l)
  have bound (j l : ℕ) (h : F j l ≠ 0) :
      (j : ℤ) + (l : ℤ) ≤ k-s.order :=
    reversal_joint_bound T s k j l h
  let triangle := (Finset.range N ×ˢ Finset.range N).filter
    (fun p : ℕ × ℕ => (p.1 : ℤ) + (p.2 : ℤ) ≤ k-s.order)
  have support_triangle : Function.support (Function.uncurry F) ⊆
      (triangle : Set (ℕ × ℕ)) := by
    intro p hp
    have hb := bound p.1 p.2 hp
    simp only [triangle, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range]
    dsimp [N]
    exact ⟨⟨by omega, by omega⟩, hb⟩
  have joint : Function.HasFiniteSupport (Function.uncurry F) :=
    triangle.finite_toSet.subset support_triangle
  have support_rectangle : Function.support (Function.uncurry F) ⊆
      (Finset.range N ×ˢ Finset.range N : Finset (ℕ × ℕ)) := by
    intro p hp
    exact (Finset.mem_filter.mp (support_triangle hp)).1
  have tail (j l : ℕ) (h : N ≤ j+l) : F j l = 0 := by
    by_contra hn
    have hb := bound j l hn
    dsimp [N] at h
    omega
  have normalize (j l : ℕ) : F j l =
      ((-1 : ℂ)^l / ((j.factorial : ℂ)*(l.factorial : ℂ))) •
        (T^(j+l)) (s.coeff (k-((j+l : ℕ) : ℤ))) := by
    have sign : (-1 : ℂ)^(k-(j : ℤ)) * (-1 : ℂ)^(k-(j : ℤ)-(l : ℤ)) =
        (-1 : ℂ)^l := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
        show (k-(j : ℤ))+(k-(j : ℤ)-(l : ℤ)) =
          2*(k-(j : ℤ)-(l : ℤ))+(l : ℤ) by omega,
        zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
      norm_num
    dsimp [F, reversalTerm]
    rw [map_smul, smul_smul, ← Module.End.mul_apply, ← pow_add]
    rw [div_mul_div_comm, sign]
    rw [show k-(j : ℤ)-(l : ℤ) = k-((j+l : ℕ) : ℤ) by omega]
    simp only [Nat.cast_add]
  calc
    (reversal T (reversal T s)).coeff k = ∑ᶠ j : ℕ, ∑ᶠ l : ℕ, F j l := by
      change (∑ᶠ j : ℕ, reversalTerm T (reversal T s) k j) = _
      apply finsum_congr
      intro j
      change (((-1 : ℂ)^(k-(j : ℤ))) / (j.factorial : ℂ)) •
        (T^j) (∑ᶠ l : ℕ, reversalTerm T s (k-(j : ℤ)) l) = _
      rw [map_finsum (T^j) (reversal_finite T s (k-(j : ℤ))),
        smul_finsum' _ ((reversal_finite T s (k-(j : ℤ))).fun_comp (map_zero (T^j)))]
    _ = ∑ p ∈ Finset.range N ×ˢ Finset.range N, F p.1 p.2 := by
      calc
        _ = ∑ᶠ p : ℕ × ℕ, F p.1 p.2 := by
          simpa only [Function.uncurry] using (finsum_curry (Function.uncurry F) joint).symm
        _ = _ := finsum_eq_sum_of_support_subset _ support_rectangle
    _ = ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range (N-j), F j l := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro j hj
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro l hl outside
      apply tail j l
      simp only [Finset.mem_range, not_lt] at outside
      omega
    _ = ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range (n+1), F j (n-j) :=
      (Finset.sum_range_diag_flip N F).symm
    _ = ∑ n ∈ Finset.range N,
        (if n = 0 then (1 : ℂ) else 0) • (T^n) (s.coeff (k-(n : ℤ))) := by
      apply Finset.sum_congr rfl
      intro n hn
      calc
        _ = ∑ j ∈ Finset.range (n+1),
            ((-1 : ℂ)^(n-j) / ((j.factorial : ℂ)*((n-j).factorial : ℂ))) •
              (T^n) (s.coeff (k-(n : ℤ))) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [normalize, Nat.add_sub_of_le (by simpa using hj)]
        _ = _ := by rw [← Finset.sum_smul, reversal_scalar_convolution]
    _ = s.coeff k := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro n hn hne
        simp [hne]
      · simp [N]

/-- Standard all-state skew symmetry, with finite sums and its formal-series meaning. -/
theorem skew_symmetry (A : StateFieldVertexAlgebra V) (a b : V) :
    (∀ n : ℤ,
      Function.HasFiniteSupport (fun j : ℕ =>
        (((-1 : ℂ) ^ (n+(j : ℤ)+1)) / (j.factorial : ℂ)) •
          (A.translation ^ j) (((A.stateField b)[[n+j]]) a)) ∧
      ((A.stateField a)[[n]]) b = ∑ᶠ j : ℕ,
        (((-1 : ℂ) ^ (n+(j : ℤ)+1)) / (j.factorial : ℂ)) •
          (A.translation ^ j) (((A.stateField b)[[n+j]]) a)) ∧
    (HahnModule.of ℂ).symm ((A.stateField a) b) =
      reversal A.translation ((HahnModule.of ℂ).symm ((A.stateField b) a)) := by
  classical
  have binom (j : ℕ) : integerBinomial (-1) j = (-1 : ℂ)^j := by
    simp [integerBinomial, Ring.choose_neg', Ring.multichoose_one,
      Units.smul_def]
  have term_reversal (n : ℤ) (j : ℕ) :
      (((-1 : ℂ) ^ (n+(j : ℤ)+1)) / (j.factorial : ℂ)) •
          (A.translation ^ j) (((A.stateField b)[[n+j]]) a) =
        reversalTerm A.translation
          ((HahnModule.of ℂ).symm ((A.stateField b) a)) (-n-1) j := by
    unfold reversalTerm
    have hc : ((HahnModule.of ℂ).symm ((A.stateField b) a)).coeff (-n-1-(j : ℤ)) =
        ((A.stateField b)[[n+j]]) a := by
      change (HVertexOperator.coeff (A.stateField b) (-n-1-(j : ℤ))) a = _
      rw [VertexOperator.coeff_eq_ncoeff]
      rw [show -(-n-1-(j : ℤ))-1 = n+(j : ℤ) by omega]
    rw [hc]
    have hs : (-1 : ℂ)^(-n-1-(j : ℤ)) = (-1 : ℂ)^(n+(j : ℤ)+1) := by
      rw [show -n-1-(j : ℤ) = -(n+(j : ℤ)+1) by omega, zpow_neg, ← inv_zpow]
      norm_num
    rw [hs]
  have modes (n : ℤ) :
      Function.HasFiniteSupport (fun j : ℕ =>
        (((-1 : ℂ) ^ (n+(j : ℤ)+1)) / (j.factorial : ℂ)) •
          (A.translation ^ j) (((A.stateField b)[[n+j]]) a)) ∧
      ((A.stateField a)[[n]]) b = ∑ᶠ j : ℕ,
        (((-1 : ℂ) ^ (n+(j : ℤ)+1)) / (j.factorial : ℂ)) •
          (A.translation ^ j) (((A.stateField b)[[n+j]]) a) := by
    have finite : Function.HasFiniteSupport (fun j : ℕ =>
        (((-1 : ℂ) ^ (n+(j : ℤ)+1)) / (j.factorial : ℂ)) •
          (A.translation ^ j) (((A.stateField b)[[n+j]]) a)) := by
      have he : (fun j : ℕ =>
          (((-1 : ℂ) ^ (n+(j : ℤ)+1)) / (j.factorial : ℂ)) •
            (A.translation ^ j) (((A.stateField b)[[n+j]]) a)) =
          reversalTerm A.translation
            ((HahnModule.of ℂ).symm ((A.stateField b) a)) (-n-1) :=
        funext (term_reversal n)
      rw [he]
      exact reversal_finite _ _ _
    refine ⟨finite, ?_⟩
    obtain ⟨leftFinite, firstFinite, secondFinite, law⟩ :=
      A.borcherds b a A.vacuum (-1) 0 n
    dsimp only at leftFinite firstFinite secondFinite law
    have rhs : (∑ᶠ i : ℕ,
        (((-1 : ℂ)^i)*integerBinomial n i) •
          (((A.stateField b)[[-1+n-i]]) (((A.stateField a)[[0+i]]) A.vacuum) -
            epsilon n • ((A.stateField a)[[0+n-i]])
              (((A.stateField b)[[-1+i]]) A.vacuum))) =
        -(epsilon n • ((A.stateField a)[[n]]) b) := by
      rw [finsum_eq_single _ 0]
      · simp [integerBinomial, A.creativity, A.creation]
      · intro i hi
        rw [A.creativity a (0+(i : ℤ)) (by omega), map_zero,
          A.creativity b (-1+(i : ℤ)) (by omega)]
        simp
    rw [rhs] at law
    have cancelSign : (-epsilon n)*(-epsilon n) = 1 := by
      simp only [epsilon, neg_mul_neg, ← mul_zpow]
      norm_num
    have scaled := congrArg (fun w : V => (-epsilon n) • w) law
    rw [smul_finsum' _ leftFinite] at scaled
    simp only [← neg_smul, smul_smul, cancelSign, one_smul] at scaled
    rw [← scaled]
    apply finsum_congr
    intro j
    rw [binom, show (-1 : ℤ)+0-(j : ℤ) = -(j : ℤ)-1 by omega,
      creation_coeff]
    simp only [smul_smul, div_eq_mul_inv]
    congr 1
    rw [epsilon, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
      zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast]
    simp
  refine ⟨modes, ?_⟩
  apply HahnSeries.ext
  funext k
  have h := (modes (-k-1)).2
  change _ = ∑ᶠ j : ℕ, reversalTerm A.translation _ k j
  change (HVertexOperator.coeff (A.stateField a) k) b = _
  rw [VertexOperator.coeff_eq_ncoeff]
  rw [h]
  apply finsum_congr
  intro j
  simpa only [show -(-k-1)-1 = k by omega] using term_reversal (-k-1) j

end
end D5.S3.VertexAlgebra.StateField.SkewSymmetry
