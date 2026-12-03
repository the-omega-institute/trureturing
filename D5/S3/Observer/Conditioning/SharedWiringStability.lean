/- GID: D5/S3/Observer/Conditioning/SharedWiringStability
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/SharedWiringStability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two shared-wiring exposures admit a dimension-free square-root inverse in total variation and a sharp binary exponent witness. -/
import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

noncomputable section
open scoped BigOperators
namespace D5.S3.Observer.Conditioning.SharedWiringStability

section
private theorem tensorVariationMassBound (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (a + b) * (c + d) ≤ 2 * (a * c + b * d + |a * d - b * c|) := by
  have habs := abs_nonneg (a * d - b * c)
  rcases le_total a b with hab | hba
  · rcases le_total c d with hcd | hdc
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd), habs]
    · nlinarith only [mul_le_mul_of_nonneg_left hdc ha, mul_le_mul_of_nonneg_right hab hd,
        neg_le_abs (a * d - b * c), habs]
  · rcases le_total c d with hcd | hdc
    · nlinarith only [mul_le_mul_of_nonneg_left hcd hb, mul_le_mul_of_nonneg_right hba hc,
        le_abs_self (a * d - b * c), habs]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hdc), habs]

/-- The entrywise variation of the symmetrized real tensor bounds the product of the variations. -/
private theorem finite_real_tensor_variation_bound {I : Type*} [Fintype I] (C D : I → ℝ) :
    (∑ i, |C i|) * (∑ i, |D i|) ≤ ∑ i, ∑ j, |C i * D j + D i * C j| := by
  classical
  let sign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1
  have abs_sign (x : ℝ) : |sign x| = 1 := by
    by_cases hx : 0 ≤ x <;> simp [sign, hx]
  have sign_mul (x : ℝ) : sign x * x = |x| := by
    by_cases hx : 0 ≤ x
    · simp [sign, hx, abs_of_nonneg hx]
    · simp [sign, hx, abs_of_nonpos (le_of_not_ge hx)]
  have sign_eq_neg (x y : ℝ) (h : sign x ≠ sign y) : sign x = -sign y := by
    by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;> simp [sign, hx, hy] at h ⊢
  let c (i : I) := |C i|
  let d (i : I) := |D i|
  let E (i : I) := sign (C i) * D i
  let P := Finset.univ.filter fun i => sign (C i) = sign (D i)
  let N := Finset.univ.filter fun i => sign (C i) ≠ sign (D i)
  have onP (i : I) (hi : i ∈ P) : E i = d i := by
    have h : sign (C i) = sign (D i) := (Finset.mem_filter.mp hi).2
    dsimp only [E, d]
    rw [h, sign_mul]
  have onN (i : I) (hi : i ∈ N) : E i = -d i := by
    have h : sign (C i) ≠ sign (D i) := (Finset.mem_filter.mp hi).2
    dsimp only [E, d]
    rw [sign_eq_neg _ _ h, neg_mul, sign_mul]
  let tensor (i j : I) := |c i * E j + E i * c j|
  have tensor_eq (i j : I) : tensor i j = |C i * D j + D i * C j| := by
    calc
      tensor i j = |(sign (C i) * sign (C j)) * (C i * D j + D i * C j)| := by
        dsimp only [tensor, c, E]
        rw [← sign_mul (C i), ← sign_mul (C j)]
        congr 1
        ring
      _ = _ := by simp only [abs_mul, abs_sign, one_mul]
  have sum_split (f : I → ℝ) :
      (∑ i ∈ P, f i) + (∑ i ∈ N, f i) = ∑ i, f i :=
    Finset.sum_filter_add_sum_filter_not ..
  have sum_mul_sum (S T : Finset I) (f g : I → ℝ) :
      (∑ i ∈ S, ∑ j ∈ T, f i * g j) = (∑ i ∈ S, f i) * (∑ j ∈ T, g j) := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  let cP := ∑ i ∈ P, c i
  let cN := ∑ i ∈ N, c i
  let dP := ∑ i ∈ P, d i
  let dN := ∑ i ∈ N, d i
  have aligned_sum {S : Finset I}
      (h : ∀ i ∈ S, ∀ j ∈ S, tensor i j = c i * d j + d i * c j) :
      (∑ i ∈ S, ∑ j ∈ S, tensor i j) = 2 * ((∑ i ∈ S, c i) * (∑ i ∈ S, d i)) := by
    calc
      _ = ∑ i ∈ S, ∑ j ∈ S, (c i * d j + d i * c j) :=
        Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => h i hi j hj
      _ = _ := by
        simp only [Finset.sum_add_distrib, sum_mul_sum]
        ring
  have pair_nonneg (i j : I) : 0 ≤ c i * d j + d i * c j := by
    dsimp only [c, d]
    positivity
  have hPP : (∑ i ∈ P, ∑ j ∈ P, tensor i j) = 2 * (cP * dP) := by
    apply aligned_sum
    intro i hi j hj
    dsimp only [tensor]
    rw [onP i hi, onP j hj, abs_of_nonneg (pair_nonneg i j)]
  have hNN : (∑ i ∈ N, ∑ j ∈ N, tensor i j) = 2 * (cN * dN) := by
    apply aligned_sum
    intro i hi j hj
    dsimp only [tensor]
    rw [onN i hi, onN j hj, mul_neg, neg_mul, ← neg_add, abs_neg,
      abs_of_nonneg (pair_nonneg i j)]
  have hPN : |cP * dN - cN * dP| ≤ ∑ i ∈ P, ∑ j ∈ N, tensor i j := by
    calc
      |cP * dN - cN * dP| =
          |∑ i ∈ P, ∑ j ∈ N, (c i * d j - d i * c j)| := by
        simp only [Finset.sum_sub_distrib, sum_mul_sum]
        change |cP * dN - cN * dP| = |cP * dN - dP * cN|
        rw [mul_comm dP cN]
      _ ≤ ∑ i ∈ P, |∑ j ∈ N, (c i * d j - d i * c j)| :=
        Finset.abs_sum_le_sum_abs ..
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        calc
          _ ≤ ∑ j ∈ N, |c i * d j - d i * c j| := Finset.abs_sum_le_sum_abs ..
          _ = _ := by
            apply Finset.sum_congr rfl
            intro j hj
            dsimp only [tensor]
            rw [onP i hi, onN j hj, ← abs_neg (c i * d j - d i * c j)]
            congr 1
            ring
  have hNP : (∑ i ∈ N, ∑ j ∈ P, tensor i j) = ∑ i ∈ P, ∑ j ∈ N, tensor i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [tensor]
    congr 1
    ring
  have split_tensor : (∑ i, ∑ j, tensor i j) =
      ((∑ i ∈ P, ∑ j ∈ P, tensor i j) + (∑ i ∈ P, ∑ j ∈ N, tensor i j)) +
      ((∑ i ∈ N, ∑ j ∈ P, tensor i j) + (∑ i ∈ N, ∑ j ∈ N, tensor i j)) := by
    calc
      _ = (∑ i ∈ P, ∑ j, tensor i j) + (∑ i ∈ N, ∑ j, tensor i j) := (sum_split _).symm
      _ = _ := by simp only [← sum_split (fun j => tensor _ j), Finset.sum_add_distrib]
  have mass_nonneg (S : Finset I) (f : I → ℝ) : 0 ≤ ∑ i ∈ S, |f i| :=
    Finset.sum_nonneg fun i _ => abs_nonneg (f i)
  calc
    _ = (cP + cN) * (dP + dN) := congrArg₂ (· * ·) (sum_split c).symm (sum_split d).symm
    _ ≤ 2 * (cP * dP + cN * dN + |cP * dN - cN * dP|) :=
      tensorVariationMassBound cP cN dP dN
        (mass_nonneg P C) (mass_nonneg N C) (mass_nonneg P D) (mass_nonneg N D)
    _ ≤ ∑ i, ∑ j, tensor i j := by
      rw [split_tensor, hPP, hNN, hNP]
      linarith only [hPN]
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => tensor_eq i j
end

section
variable {I : Type*} [Fintype I]

/-- Full variation mass of a real vector on a finite alphabet. -/
def fullVariation (f : I → ℝ) : ℝ := ∑ i, |f i|

/-- Full variation mass of a real matrix on the product alphabet. -/
def jointFull (M : I → I → ℝ) : ℝ := ∑ i, ∑ j, |M i j|

/-- Total variation distance of two finite probability vectors. -/
def dTV (μ ν : I → ℝ) : ℝ := fullVariation (fun i => μ i - ν i) / 2

/-- A finite probability vector has nonnegative entries and total mass one. -/
def IsProbabilityVector (μ : I → ℝ) : Prop := (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i) = 1

/-- The two independent draws conditional on one shared fair wiring bit. -/
def sharedJoint (σ : I ≃ I) (μ : I → ℝ) (i j : I) : ℝ :=
  (μ i * μ j + μ (σ i) * μ (σ j)) / 2

/-- The symmetric part under the wiring involution. -/
def symmPart (σ : I ≃ I) (μ : I → ℝ) (i : I) : ℝ := (μ i + μ (σ i)) / 2

/-- The antisymmetric part under the wiring involution. -/
def oddPart (σ : I ≃ I) (μ : I → ℝ) (i : I) : ℝ := (μ i - μ (σ i)) / 2

/-- The first marginal of the shared-wiring law is the symmetric part. -/
private theorem sharedJoint_marginal (σ : I ≃ I) (μ : I → ℝ) (hμ : (∑ i, μ i) = 1)
    (i : I) : (∑ j, sharedJoint σ μ i j) = symmPart σ μ i := by
  have hperm : (∑ j, μ (σ j)) = 1 := (σ.sum_comp μ).trans hμ
  simp only [sharedJoint, symmPart, ← Finset.sum_div, Finset.sum_add_distrib,
    ← Finset.mul_sum, hμ, hperm, mul_one]

omit [Fintype I] in
/-- Interchanging the two draws preserves the shared-wiring law. -/
private theorem sharedJoint_symm (σ : I ≃ I) (μ : I → ℝ) (i j : I) :
    sharedJoint σ μ i j = sharedJoint σ μ j i := by
  unfold sharedJoint
  ring

/-- The second marginal is also the symmetric part. -/
private theorem sharedJoint_second_marginal (σ : I ≃ I) (μ : I → ℝ) (hμ : (∑ i, μ i) = 1)
    (j : I) : (∑ i, sharedJoint σ μ i j) = symmPart σ μ j := by
  calc
    _ = ∑ i, sharedJoint σ μ j i :=
      Finset.sum_congr rfl (fun i _ => sharedJoint_symm σ μ i j)
    _ = _ := sharedJoint_marginal σ μ hμ j

/-- The shared-wiring readout is a genuine joint probability law. -/
private theorem sharedJoint_probability (σ : I ≃ I) (μ : I → ℝ) (hμ : IsProbabilityVector μ) :
    (∀ i j, 0 ≤ sharedJoint σ μ i j) ∧ (∑ i, ∑ j, sharedJoint σ μ i j) = 1 := by
  refine ⟨?_, ?_⟩
  · intro i j
    unfold sharedJoint
    exact div_nonneg
      (add_nonneg (mul_nonneg (hμ.1 i) (hμ.1 j))
        (mul_nonneg (hμ.1 (σ i)) (hμ.1 (σ j)))) (by norm_num)
  · calc
      _ = ∑ i, symmPart σ μ i :=
        Finset.sum_congr rfl (fun i _ => sharedJoint_marginal σ μ hμ.2 i)
      _ = 1 := by
        simp only [symmPart, ← Finset.sum_div, Finset.sum_add_distrib,
          σ.sum_comp μ, hμ.2]; norm_num

private theorem fullVariation_add_le (f g : I → ℝ) :
    fullVariation (fun i => f i + g i) ≤ fullVariation f + fullVariation g := by
  unfold fullVariation
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => abs_add_le (f i) (g i))

/-- Stability up to a single global reflection, conditional on the finite real tensor inequality. -/
private theorem sharedJoint_stability (σ : I ≃ I) (hσ : Function.Involutive σ)
    (μ ν : I → ℝ) (hμ : IsProbabilityVector μ) (hν : IsProbabilityVector ν)
    (tensor : ∀ C D : I → ℝ,
      fullVariation C * fullVariation D ≤ ∑ i, ∑ j, |C i * D j + D i * C j|) :
    let δ := jointFull (fun i j => sharedJoint σ μ i j - sharedJoint σ ν i j) / 2
    min (dTV μ ν) (dTV μ (ν ∘ σ)) ≤ δ + Real.sqrt δ := by
  let S := symmPart σ μ
  let T := symmPart σ ν
  let A := oddPart σ μ
  let B := oddPart σ ν
  let C : I → ℝ := fun i => A i - B i
  let D : I → ℝ := fun i => A i + B i
  let H : I → I → ℝ := fun i j => sharedJoint σ μ i j - sharedJoint σ ν i j
  let δ := jointFull H / 2
  change min (dTV μ ν) (dTV μ (ν ∘ σ)) ≤ δ + Real.sqrt δ
  have hδ : 0 ≤ δ := by
    unfold δ jointFull
    exact div_nonneg
      (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg (H i j))))
      (by norm_num)
  -- Marginalization contracts full variation.
  have hmass (i : I) : S i - T i = ∑ j, H i j := by
    simp only [S, T, H, Finset.sum_sub_distrib, sharedJoint_marginal σ μ hμ.2,
      sharedJoint_marginal σ ν hν.2]
  have hST : fullVariation (fun i => S i - T i) ≤ 2 * δ := by
    calc
      _ = ∑ i, |∑ j, H i j| := by
        unfold fullVariation
        exact Finset.sum_congr rfl (fun i _ => congrArg abs (hmass i))
      _ ≤ jointFull H := by
        unfold jointFull
        exact Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs (H i) Finset.univ)
      _ = 2 * δ := by unfold δ; ring
  -- Subtracting the reflected first coordinate isolates the odd-odd residual.
  have hCD (i j : I) : C i * D j + D i * C j = H i j - H (σ i) j := by
    dsimp [C, D, A, B, oddPart, H, sharedJoint]
    rw [hσ i]
    ring
  have hproduct : fullVariation C * fullVariation D ≤ 4 * δ := by
    calc
      _ ≤ ∑ i, ∑ j, |C i * D j + D i * C j| := tensor C D
      _ = ∑ i, ∑ j, |H i j - H (σ i) j| := by simp only [hCD]
      _ ≤ ∑ i, ∑ j, (|H i j| + |H (σ i) j|) := by
        refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (H i j) (-H (σ i) j)
      _ = jointFull H + jointFull H := by
        simp only [Finset.sum_add_distrib, σ.sum_comp (fun i => ∑ j, |H i j|), jointFull]
      _ = 4 * δ := by unfold δ; ring
  -- At least one of the two odd-part errors is at most twice the square root.
  have hsmall : fullVariation C ≤ 2 * Real.sqrt δ ∨ fullVariation D ≤ 2 * Real.sqrt δ := by
    by_cases hC : fullVariation C ≤ 2 * Real.sqrt δ
    · exact Or.inl hC
    · right
      by_contra hD
      have hClt : 2 * Real.sqrt δ < fullVariation C := lt_of_not_ge hC
      have hDlt : 2 * Real.sqrt δ < fullVariation D := lt_of_not_ge hD
      have hb : 0 ≤ 2 * Real.sqrt δ := mul_nonneg (by norm_num) (Real.sqrt_nonneg δ)
      have hCpos : 0 < fullVariation C := lt_of_le_of_lt hb hClt
      have hlt : (2 * Real.sqrt δ) * (2 * Real.sqrt δ) <
          fullVariation C * fullVariation D := by
        calc
          _ ≤ fullVariation C * (2 * Real.sqrt δ) := mul_le_mul_of_nonneg_right hClt.le hb
          _ < _ := mul_lt_mul_of_pos_left hDlt hCpos
      have heq : (2 * Real.sqrt δ) * (2 * Real.sqrt δ) = 4 * δ := by
        calc
          _ = 4 * (Real.sqrt δ) ^ 2 := by ring
          _ = _ := by rw [Real.sq_sqrt hδ]
      rw [heq] at hlt
      exact (not_lt_of_ge hproduct) hlt
  -- The symmetric error is common to both possible global orientations.
  have hDirect : fullVariation (fun i => μ i - ν i) ≤
      fullVariation (fun i => S i - T i) + fullVariation C := by
    have heq : (fun i => μ i - ν i) = (fun i => (S i - T i) + C i) := by
      funext i
      dsimp [S, T, C, A, B, symmPart, oddPart]
      ring
    rw [heq]
    exact fullVariation_add_le _ _
  have hReflected : fullVariation (fun i => μ i - ν (σ i)) ≤
      fullVariation (fun i => S i - T i) + fullVariation D := by
    have heq : (fun i => μ i - ν (σ i)) = (fun i => (S i - T i) + D i) := by
      funext i
      dsimp [S, T, D, A, B, symmPart, oddPart]
      ring
    rw [heq]
    exact fullVariation_add_le _ _
  rcases hsmall with hC | hD
  · refine (min_le_left _ _).trans ?_
    unfold dTV
    linarith only [hDirect, hST, hC]
  · refine (min_le_right _ _).trans ?_
    change fullVariation (fun i => μ i - ν (σ i)) / 2 ≤ δ + Real.sqrt δ
    linarith only [hReflected, hST, hD]
end

section
/-- Positive and negative masses of the coin with bias t. -/
def coin (t : ℝ) (i : Bool) : ℝ := if i then 1/2+t else 1/2-t

private def distance (u v : Bool → ℝ) : ℝ :=
  (|u false-v false|+|u true-v true|)/2

private def pair (u : Bool → ℝ) (i j : Bool) : ℝ :=
  (u i*u j+u (!i)*u (!j))/2

private def pairDistance (u v : Bool → Bool → ℝ) : ℝ :=
  (|u false false-v false false|+|u false true-v false true|+
    |u true false-v true false|+|u true true-v true true|)/2

/-- At every permitted nonnegative bias t the orbital input distance is t and the
shared-joint distance is twice its square. -/
private theorem fair_bias_witness (t : ℝ) (lo : 0≤t) (hi : t≤1/2) :
    (∀ i, 0≤coin t i) ∧ coin t false+coin t true=1 ∧
    min (distance (coin 0) (coin t)) (distance (coin 0) (fun i => coin t (!i))) = t ∧
    pairDistance (pair (coin 0)) (pair (coin t)) = 2*t^2 := by
  have low (i : Bool) : 0≤coin t i := by
    cases i <;> simp [coin] <;> linarith
  have even : (pair (coin t) false false) = 1/4+t^2 := by
    simp [pair,coin]
    ring
  have odd : (pair (coin t) false true) = 1/4-t^2 := by
    simp [pair,coin]
    ring
  have comm (i j : Bool) : pair (coin t) i j = pair (coin t) j i := by
    unfold pair
    ring
  have high : pair (coin t) true true = 1/4+t^2 := by
    simp [pair,coin]
    ring
  refine ⟨low,by norm_num [coin],?_,?_⟩
  · simp [distance,coin, abs_of_nonneg lo]
  · rw [pairDistance,even,odd,comm true false,odd,high]
    norm_num [pair,coin,abs_of_nonneg (sq_nonneg t), abs_of_nonpos (neg_nonpos.mpr (sq_nonneg t))]
    ring
end

/-- A finite calibrated alphabet with a globally reversible wiring. -/
structure Design where
  size : ℕ
  flip : Fin size ≃ Fin size
  twice : Function.Involutive flip

abbrev State (W : Design) := Fin W.size → ℝ

/-- The matrix of observed probabilities at each signed pair of labels. -/
def read (W : Design) (μ : State W) : Fin W.size → Fin W.size → ℝ := sharedJoint W.flip μ

/-- The full-variation upper bound for all inputs, together with the binary extremal exponent. -/
def stabilityLaw (W : Design) (observe : State W → Fin W.size → Fin W.size → ℝ) : Prop :=
  (∀ μ ν : State W, IsProbabilityVector μ → IsProbabilityVector ν →
    let δ := jointFull (fun i j => observe μ i j - observe ν i j)/2
    min (dTV μ ν) (dTV μ (ν ∘ W.flip)) ≤ δ + Real.sqrt δ) ∧
  ∀ t : ℝ, 0≤t → t≤1/2 →
    (∀ i, 0≤coin t i) ∧ coin t false+coin t true=1 ∧
    min (distance (coin 0) (coin t)) (distance (coin 0) (fun i => coin t (!i))) = t ∧
    pairDistance (pair (coin 0)) (pair (coin t)) = 2*t^2

/-- At joint total variation δ, reflection-orbit error is at most δ+√δ.
The full binary bias range has input distance t and joint distance 2t². -/
theorem shared_wiring_stability (W : Design) : stabilityLaw W (read W) := by
  refine ⟨?_,fair_bias_witness⟩
  intro μ ν P Q
  exact sharedJoint_stability W.flip W.twice μ ν P Q finite_real_tensor_variation_bound

end D5.S3.Observer.Conditioning.SharedWiringStability
