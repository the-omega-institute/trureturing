/- GID: D5/S3/VertexAlgebra/TwistedGround/FiniteMode/BoundedStressSamples
   generality: G
   mirror-B: D5/B/S3/VertexAlgebra/TwistedGround/FiniteMode/BoundedStressSamples
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Shared ordered character and centered-flow sample weights with Banach noise bounds. -/
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Tactic

/-! Shared finite collar and centered-flow readouts with explicit norm conditioning. -/

noncomputable section
open scoped BigOperators
namespace D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressSamples

/-- Three collar indices and two flow signs, used for every extracted shell. -/
abbrev SampleIndex (J : ℕ) := ZMod J × ZMod J × ZMod J × Bool × Bool

/-- Negative selecting character with the deheating coefficient. -/
def filterWeight (q : ℝ) (J e : ℕ) [NeZero J] (j : ZMod J) : ℂ :=
  (q : ℂ) ^ (-(e : ℤ)) / (J : ℂ) * ZMod.stdAddChar (-(j * (e : ZMod J)))

/-- `true` is the positive flow time, and `false` the negative time. -/
def flowSign (b : Bool) : ℂ := if b then 1 else -1

/-- Coefficient of a centered unitary difference `(W(s)-W(-s))/(2is)`. -/
def flowWeight (s : ℝ) (b : Bool) : ℂ :=
  flowSign b / (2 * (s : ℂ) * Complex.I)

/-- Literal ordered product of three filter weights and two flow weights. -/
def sampleWeight (q : ℝ) (J e : ℕ) [NeZero J] (s t : ℝ)
    (p : SampleIndex J) : ℂ :=
  filterWeight q J 4 p.1 * flowWeight s p.2.2.2.1 *
    filterWeight q J e p.2.1 * flowWeight t p.2.2.2.2 *
    filterWeight q J 4 p.2.2.1

private lemma char_norm (J : ℕ) [NeZero J] (j : ZMod J) :
    ‖ZMod.stdAddChar j‖ = 1 := by
  simp [ZMod.stdAddChar_apply]

private lemma flowSign_norm (b : Bool) : ‖flowSign b‖ = 1 := by
  cases b <;> norm_num [flowSign]

private lemma filterWeight_norm (q : ℝ) (hq : 0 < q) (J e : ℕ) [NeZero J]
    (j : ZMod J) : ‖filterWeight q J e j‖ = q ^ (-(e : ℤ)) / J := by
  simp [filterWeight, norm_mul, norm_div, norm_zpow, char_norm,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]

/-- The coefficient budget of one filter is independent of the number of nodes. -/
theorem filter_weight_budget (q : ℝ) (hq : 0 < q) (J e : ℕ) [NeZero J] :
    ∑ j : ZMod J, ‖filterWeight q J e j‖ = q ^ (-(e : ℤ)) := by
  simp_rw [filterWeight_norm q hq]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hJ : (J : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne J
  field_simp

private lemma flowWeight_norm (s : ℝ) (hs : 0 < s) (b : Bool) :
    ‖flowWeight s b‖ = 1 / (2 * s) := by
  simp [flowWeight, norm_div, norm_mul, flowSign_norm,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]

private lemma deheat_product (q : ℝ) (hq : 0 < q) (e : ℕ) :
    q ^ (-(4 : ℤ)) * q ^ (-(e : ℤ)) * q ^ (-(4 : ℤ)) =
      q ^ (-((8 + e : ℕ) : ℤ)) := by
  rw [← zpow_add₀ hq.ne', ← zpow_add₀ hq.ne']
  congr 1
  omega

private lemma sampleWeight_norm (q : ℝ) (hq : 0 < q) (J e : ℕ) [NeZero J]
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (p : SampleIndex J) :
    ‖sampleWeight q J e s t p‖ =
      q ^ (-((8 + e : ℕ) : ℤ)) / (4 * s * t * (J : ℝ) ^ 3) := by
  simp only [sampleWeight, norm_mul, filterWeight_norm q hq,
    flowWeight_norm s hs, flowWeight_norm t ht]
  rw [← deheat_product q hq e]
  generalize q ^ (-(4 : ℤ)) = a
  generalize q ^ (-(e : ℤ)) = b
  have hJ : (J : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne J
  field_simp
  <;> ring

/-- The table has exactly `4 J^3` entries, regardless of the chosen output shell. -/
theorem sample_count (J : ℕ) [NeZero J] : Fintype.card (SampleIndex J) = 4 * J ^ 3 := by
  simp only [SampleIndex, Fintype.card_prod, ZMod.card, Fintype.card_bool]
  ring

/-- Exact total absolute weight of the ordered two-stress readout. -/
theorem sample_weight_budget (q : ℝ) (hq : 0 < q) (J e : ℕ) [NeZero J]
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    ∑ p : SampleIndex J, ‖sampleWeight q J e s t p‖ =
      q ^ (-((8 + e : ℕ) : ℤ)) / (s * t) := by
  simp_rw [sampleWeight_norm q hq J e s t hs ht]
  simp only [Finset.sum_const, Finset.card_univ, sample_count, nsmul_eq_mul]
  have hJ : (J : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne J
  push_cast
  field_simp
  <;> ring

section Banach
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A shared table is read with a shell-dependent middle character only. -/
def sampleReadout (q : ℝ) (J e : ℕ) [NeZero J] (s t : ℝ)
    (V : SampleIndex J → E) : E :=
  ∑ p, sampleWeight q J e s t p • V p


/-- The bounded linear readout acts on the shared table with its supremum norm. -/
def sampleReadoutL (q : ℝ) (J e : ℕ) [NeZero J] (s t : ℝ) :
    (SampleIndex J → E) →L[ℂ] E :=
  ∑ p, sampleWeight q J e s t p • ContinuousLinearMap.proj p

/-- Its operator norm is controlled by the exact absolute coefficient budget. -/
theorem sample_readout_l_norm (q : ℝ) (hq : 0 < q) (J e : ℕ) [NeZero J]
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    ‖sampleReadoutL (E := E) q J e s t‖ ≤
      q ^ (-((8 + e : ℕ) : ℤ)) / (s * t) := by
  apply ContinuousLinearMap.opNorm_le_bound
  · positivity
  intro V
  simp only [sampleReadoutL, sum_apply,
    smul_apply, ContinuousLinearMap.proj_apply]
  calc
    _ ≤ ∑ p : SampleIndex J, ‖sampleWeight q J e s t p • V p‖ := norm_sum_le _ _
    _ = ∑ p : SampleIndex J, ‖sampleWeight q J e s t p‖ * ‖V p‖ := by
      simp only [norm_smul]
    _ ≤ ∑ p : SampleIndex J, ‖sampleWeight q J e s t p‖ * ‖V‖ := by
      apply Finset.sum_le_sum
      intro p _
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm V p) (norm_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul, sample_weight_budget q hq J e s t hs ht]

/-- Entrywise error in any complex normed target, including matrix operator norm. -/
theorem sample_readout_noise (q : ℝ) (hq : 0 < q) (J e : ℕ) [NeZero J]
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (V V' : SampleIndex J → E) (η : ℝ)
    (hη : ∀ p, ‖V p - V' p‖ ≤ η) :
    ‖sampleReadout q J e s t V - sampleReadout q J e s t V'‖ ≤
      η * q ^ (-((8 + e : ℕ) : ℤ)) / (s * t) := by
  have hd : sampleReadout q J e s t V - sampleReadout q J e s t V' =
      ∑ p, sampleWeight q J e s t p • (V p - V' p) := by
    simp [sampleReadout, smul_sub, Finset.sum_sub_distrib]
  rw [hd]
  calc
    _ ≤ ∑ p : SampleIndex J, ‖sampleWeight q J e s t p • (V p - V' p)‖ :=
      norm_sum_le _ _
    _ = ∑ p : SampleIndex J, ‖sampleWeight q J e s t p‖ * ‖V p - V' p‖ := by
      simp only [norm_smul]
    _ ≤ ∑ p : SampleIndex J, ‖sampleWeight q J e s t p‖ * η := by
      apply Finset.sum_le_sum
      intro p _
      exact mul_le_mul_of_nonneg_left (hη p) (norm_nonneg _)
    _ = η * q ^ (-((8 + e : ℕ) : ℤ)) / (s * t) := by
      rw [← Finset.sum_mul, sample_weight_budget q hq J e s t hs ht]
      ring

/-- All three amplitudes are functions of the same table, with shells 10, 13 and 16. -/
def threeReadouts (q : ℝ) (J : ℕ) [NeZero J] (s t : ℝ)
    (V : SampleIndex J → E) : Fin 3 → E :=
  fun n => sampleReadout q J (4 + 3 * (n.val + 2)) s t V

/-- Simultaneous measurement conditioning for `n=2,3,4`, including the fourth mode. -/
theorem three_readouts_noise (q : ℝ) (hq : 0 < q) (J : ℕ) [NeZero J]
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (V V' : SampleIndex J → E) (η : ℝ)
    (hη : ∀ p, ‖V p - V' p‖ ≤ η) :
    ∀ n : Fin 3, ‖threeReadouts q J s t V n - threeReadouts q J s t V' n‖ ≤
      η * q ^ (-((12 + 3 * (n.val + 2) : ℕ) : ℤ)) / (s * t) := by
  intro n
  simpa only [threeReadouts, show 8 + (4 + 3 * (n.val + 2)) =
    12 + 3 * (n.val + 2) by omega] using
    sample_readout_noise q hq J (4 + 3 * (n.val + 2)) s t hs ht V V' η hη

end Banach

section Algebra
variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- A character filter on an arbitrary noncommutative algebra. -/
def filtered (q : ℝ) (J e : ℕ) [NeZero J] (C : ZMod J → A) : A :=
  ∑ j, filterWeight q J e j • C j

/-- The bounded centered flow operation, keeping its actual two signs. -/
def centered (s : ℝ) (W : Bool → A) : A :=
  ∑ b, flowWeight s b • W b

/-- The ordered collar/flow table. No factors are commuted. -/
def orderedTable (J : ℕ) [NeZero J] (C : ZMod J → A) (W U : Bool → A)
    (p : SampleIndex J) : A :=
  C p.1 * W p.2.2.2.1 * C p.2.1 * U p.2.2.2.2 * C p.2.2.1

/-- Distributivity identifies the common finite table with the actual ordered product. -/
theorem ordered_expansion (q : ℝ) (J e : ℕ) [NeZero J] (s t : ℝ)
    (C : ZMod J → A) (W U : Bool → A) :
    filtered q J 4 C * centered s W * filtered q J e C *
      centered t U * filtered q J 4 C =
      ∑ p : SampleIndex J, sampleWeight q J e s t p • orderedTable J C W U p := by
  simp only [filtered, centered, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, smul_smul, Finset.smul_sum,
    Fintype.sum_prod_type, sampleWeight, orderedTable]
  simp_rw [Finset.sum_comm (γ := Bool) (α := ZMod J)]
  rw [Finset.sum_comm_cycle (γ := ZMod J) (α := ZMod J) (κ := ZMod J)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm (γ := ZMod J) (α := ZMod J)]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm (γ := Bool) (α := Bool)]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro τ _
  congr 1
  ring

end Algebra
end D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressSamples
