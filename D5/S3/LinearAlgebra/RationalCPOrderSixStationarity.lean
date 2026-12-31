/- GID: D5/S3/LinearAlgebra/RationalCPOrderSixStationarity
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/RationalCPOrderSixStationarity
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Finite simplex stationarity for an actual symmetric quadratic form. -/
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Matrix.Order
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section
open Matrix Set Filter
open scoped Matrix BigOperators Topology
set_option autoImplicit false
namespace D5.S3.LinearAlgebra.RationalCPOrderSixStationarity
abbrev Vec := Fin 6 → ℝ
abbrev Mat := Matrix (Fin 6) (Fin 6) ℝ
def quad (S : Mat) (x : Vec) : ℝ := x ⬝ᵥ (S *ᵥ x)
def Simplex (x : Vec) : Prop := (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1

theorem quad_add_smul {S : Mat} (hs : S.IsSymm) (x y : Vec) (t : ℝ) :
    quad S (x + t • y) = quad S x + 2*t*(y ⬝ᵥ (S *ᵥ x)) + t^2*quad S y := by
  have hxy : x ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ (S *ᵥ x) := by
    simpa only [hs.eq] using Matrix.dotProduct_transpose_mulVec S x y
  simp only [quad, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hxy]
  ring

theorem simplex_compact : IsCompact {x : Vec | Simplex x} := by
  have hc : IsCompact (Set.Icc (0 : Vec) 1) := isCompact_Icc
  have hs : IsClosed {x : Vec | (∑ i, x i) = 1} :=
    isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const
  convert hc.inter_right hs using 1
  ext x
  change Simplex x ↔ (0 ≤ x ∧ x ≤ 1) ∧ (∑ i, x i) = 1
  constructor
  · rintro ⟨hn, hsum⟩
    refine ⟨⟨hn, fun i => ?_⟩, hsum⟩
    change x i ≤ (1:ℝ)
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
  · rintro ⟨⟨hn,_⟩,hsum⟩
    exact ⟨hn,hsum⟩

theorem simplex_nonempty : {x : Vec | Simplex x}.Nonempty := by
  refine ⟨Pi.single 0 1, ?_⟩
  constructor
  · intro i
    by_cases h : i = 0 <;> simp [Pi.single, h]
  · simp

theorem quad_continuous (S : Mat) : Continuous (quad S) := by
  unfold quad
  simp only [dotProduct, Matrix.mulVec_apply_eq_sum]
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul
    (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))

theorem exists_minimum (S : Mat) : ∃ x : Vec, Simplex x ∧
    ∀ y : Vec, Simplex y → quad S x ≤ quad S y := by
  obtain ⟨x,hx,hm⟩ := simplex_compact.exists_isMinOn simplex_nonempty (quad_continuous S).continuousOn
  exact ⟨x,hx,fun y hy => hm hy⟩

theorem row_eq_of_min {S : Mat} (hs : S.IsSymm) (x : Vec) (hx : Simplex x)
    (hmin : ∀ y : Vec, Simplex y → quad S x ≤ quad S y)
    (i j : Fin 6) (hi : 0 < x i) (hj : 0 < x j) :
    (S *ᵥ x) i = (S *ᵥ x) j := by
  classical
  by_cases hij : i = j
  · simp [hij]
  let d : Vec := Pi.single i 1 - Pi.single j 1
  have hd : (∑ k, d k) = 0 := by
    simp [d, Pi.sub_apply, Finset.sum_sub_distrib]
  let p : ℝ → ℝ := fun t => quad S x + t * (2 * (d ⬝ᵥ (S *ᵥ x))) + t^2 * quad S d
  have hp : IsLocalMin p 0 := by
    change ∀ᶠ t : ℝ in 𝓝 0, p 0 ≤ p t
    refine Metric.eventually_nhds_iff.mpr ⟨min (x i) (x j), lt_min hi hj, ?_⟩
    intro t ht
    rw [Real.dist_eq, sub_zero, lt_min_iff] at ht
    have hti := abs_lt.mp ht.1
    have htj := abs_lt.mp ht.2
    have hsimplex : Simplex (x + t • d) := by
      constructor
      · intro k
        change 0 ≤ x k + t * ((Pi.single i 1 : Vec) k - (Pi.single j 1 : Vec) k)
        by_cases hki : k = i
        · subst k
          rw [Pi.single_eq_same, Pi.single_eq_of_ne hij]
          norm_num
          linarith
        · by_cases hkj : k = j
          · subst k
            rw [Pi.single_eq_of_ne (Ne.symm hij), Pi.single_eq_same]
            norm_num
            linarith
          · simpa [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj] using hx.1 k
      · simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hd] using hx.2
    have h := hmin _ hsimplex
    rw [quad_add_smul hs] at h
    simpa [p, mul_assoc, mul_comm, mul_left_comm] using h
  have hder : HasDerivAt p (2 * (d ⬝ᵥ (S *ᵥ x))) 0 := by
    have h1 := (hasDerivAt_id (0:ℝ)).mul_const (2 * (d ⬝ᵥ (S *ᵥ x)))
    have h2 := ((hasDerivAt_id (0:ℝ)).pow 2).mul_const (quad S d)
    convert (h1.add h2).const_add (quad S x) using 1
    · funext t
      simp [p, id]
      ring
    · norm_num [id]
  have hz := hp.hasDerivAt_eq_zero hder
  have he : d ⬝ᵥ (S *ᵥ x) = (S *ᵥ x) i - (S *ᵥ x) j := by
    simp [d, sub_dotProduct]
  linarith

theorem stationary_of_min {S : Mat} (hs : S.IsSymm) (x : Vec) (hx : Simplex x)
    (hmin : ∀ y : Vec, Simplex y → quad S x ≤ quad S y) :
    ∀ i, 0 < x i → (S *ᵥ x) i = quad S x := by
  intro i hi
  have he : quad S x = ∑ j, x j * (S *ᵥ x) i := by
    unfold quad dotProduct
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : 0 < x j
    · rw [row_eq_of_min hs x hx hmin j i hj hi]
    · have hzero : x j = 0 := le_antisymm (le_of_not_gt hj) (hx.1 j)
      simp [hzero]
  rw [← Finset.sum_mul, hx.2, one_mul] at he
  exact he.symm

theorem quad_normalize (S : Mat) (x : Vec) (s : ℝ) (hs : s ≠ 0) :
    quad S (fun i => x i / s) = quad S x / s^2 := by
  have he : (fun i => x i / s) = s⁻¹ • x := by
    funext i
    simp [div_eq_mul_inv, mul_comm]
  rw [he]
  simp only [quad, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  field_simp


theorem sum_pos_of_nonzero (x : Vec) (hn : ∀ i, 0 ≤ x i) (hx : x ≠ 0) :
    0 < ∑ i, x i := by
  have hpos : ∃ i, 0 < x i := by
    by_contra! hh
    apply hx
    funext i
    exact le_antisymm (hh i) (hn i)
  obtain ⟨i,hi⟩ := hpos
  exact hi.trans_le (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i))

theorem normalized_simplex (x : Vec) (hn : ∀ i, 0 ≤ x i) (hx : x ≠ 0) :
    Simplex (fun i => x i / (∑ j, x j)) := by
  have hp := sum_pos_of_nonzero x hn hx
  refine ⟨fun i => div_nonneg (hn i) hp.le, ?_⟩
  rw [← Finset.sum_div, div_self hp.ne']

end D5.S3.LinearAlgebra.RationalCPOrderSixStationarity
