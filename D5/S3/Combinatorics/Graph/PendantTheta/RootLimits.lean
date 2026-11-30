/- GID: D5/S3/Combinatorics/Graph/PendantTheta/RootLimits
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/PendantTheta/RootLimits
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Positive-index pendant theta root limits are the fixed point and equimodular locus. -/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Root limits of the difference-of-powers formula for pendant theta graphs. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.PendantTheta.RootLimits

public section

open Filter Set
open scoped Topology

/-- The candidate evaluation of the connected domination polynomial. -/
@[expose] noncomputable def rootValue (n : ℕ) (z : ℂ) : ℂ :=
  z ^ 2 * (1 + z) ^ 2 * ((1 + z) ^ (2 * n) - (1 + 2 * z) ^ n)

/-- Each positive-index root belongs to the fixed point or the equimodular locus. -/
theorem root_mem_locus {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : rootValue n z = 0) :
    z = -1 ∨ ‖1 + z‖ ^ 2 = ‖1 + 2 * z‖ := by
  by_cases hz₀ : z = 0
  · right
    simp [hz₀]
  by_cases hz₁ : z = -1
  · exact Or.inl hz₁
  have ha : 1 + z ≠ 0 := by
    intro h
    apply hz₁
    linear_combination h
  have hb : (1 + z) ^ (2 * n) = (1 + 2 * z) ^ n := by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp hz).resolve_left
      (mul_ne_zero (pow_ne_zero _ hz₀) (pow_ne_zero _ ha))
  have hnorm := congrArg (fun w : ℂ => ‖w‖) hb
  rw [pow_mul, norm_pow, norm_pow, norm_pow] at hnorm
  exact Or.inr ((pow_left_inj₀ (sq_nonneg _) (norm_nonneg _) hn.ne').mp hnorm)

private theorem pole_ne_of_locus {z : ℂ} (hz : ‖1 + z‖ ^ 2 = ‖1 + 2 * z‖) :
    1 + 2 * z ≠ 0 := by
  intro hp
  have ha : 1 + z ≠ 0 := by
    intro h
    have : (1 : ℂ) = 0 := by linear_combination 2 * h - hp
    exact one_ne_zero this
  rw [hp, norm_zero] at hz
  exact (pow_ne_zero _ (norm_ne_zero_iff.mpr ha)) hz

/-- The closed locus contains every limit of positive-index roots. -/
theorem limit_mem_locus {z : ℂ} {indices : ℕ → ℕ} {roots : ℕ → ℂ}
    (hpos : ∀ k, 0 < indices k) (hroot : ∀ k, rootValue (indices k) (roots k) = 0)
    (hlim : Tendsto roots atTop (𝓝 z)) :
    z = -1 ∨ ‖1 + z‖ ^ 2 = ‖1 + 2 * z‖ := by
  have hc : IsClosed ({-1} ∪ {w : ℂ | ‖1 + w‖ ^ 2 = ‖1 + 2 * w‖}) :=
    isClosed_singleton.union (isClosed_eq (by fun_prop) (by fun_prop))
  exact hc.mem_of_tendsto hlim (Eventually.of_forall fun k => root_mem_locus (hpos k) (hroot k))

/-- Every unit complex number is a limit of roots of unity with prescribed positive orders
(the order divides `k + 1`). -/
private theorem unit_roots_tendsto {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ u : ℕ → ℂ, (∀ k, u k ^ (k + 1) = 1) ∧ Tendsto u atTop (𝓝 w) := by
  let t : ℝ := (Complex.arg w + 2 * Real.pi) / (2 * Real.pi)
  have ht : 0 ≤ t := by
    apply div_nonneg _ (by positivity)
    linarith [Complex.neg_pi_lt_arg w, Real.pi_pos]
  let f : ℕ → ℝ := fun k => (⌊t * (k + 1 : ℕ)⌋₊ : ℝ) / (k + 1 : ℕ)
  have hf : Tendsto f atTop (𝓝 t) := by
    have hnat : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact (tendsto_nat_floor_mul_div_atTop ht).comp hnat
  let e : ℝ → ℂ := fun a => Complex.exp ((a : ℂ) * (2 * Real.pi * Complex.I))
  have he : Continuous e := by
    dsimp [e]
    fun_prop
  have hew : e t = w := by
    have hπ : (2 * (Real.pi : ℂ)) ≠ 0 := by
      exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
    have harg : Complex.exp ((Complex.arg w : ℂ) * Complex.I) = w := by
      simpa [hw] using Complex.norm_mul_exp_arg_mul_I w
    unfold e t
    push_cast
    rw [show ((Complex.arg w : ℂ) + 2 * Real.pi) / (2 * Real.pi) *
        (2 * Real.pi * Complex.I) =
        (Complex.arg w : ℂ) * Complex.I + 2 * Real.pi * Complex.I by
          field_simp,
      Complex.exp_add, harg, Complex.exp_two_pi_mul_I, mul_one]
  refine ⟨e ∘ f, ?_, hew ▸ he.continuousAt.tendsto.comp hf⟩
  intro k
  have hk : (↑(k + 1) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  change Complex.exp ((f k : ℂ) * (2 * Real.pi * Complex.I)) ^ (k + 1) = 1
  rw [← Complex.exp_nat_mul]
  simp only [f, Complex.ofReal_div, Complex.ofReal_natCast]
  rw [← mul_assoc, mul_div_cancel₀ _ hk]
  exact Complex.exp_nat_mul_two_pi_mul_I _

/-- Each point of the equimodular locus can be approached by roots of every successive
positive index. -/
theorem locus_root_sequence {z : ℂ} (hz : ‖1 + z‖ ^ 2 = ‖1 + 2 * z‖) :
    ∃ roots : ℕ → ℂ, (∀ k, rootValue (k + 1) (roots k) = 0) ∧
      Tendsto roots atTop (𝓝 z) := by
  by_cases hz₀ : z = 0
  · exact ⟨fun _ => z, fun _ => by simp [rootValue, hz₀], tendsto_const_nhds⟩
  have hp := pole_ne_of_locus hz
  let w : ℂ := (1 + z) ^ 2 / (1 + 2 * z)
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_div, norm_pow, hz, div_self (norm_ne_zero_iff.mpr hp)]
  have hrel : (1 + z) ^ 2 = w * (1 + 2 * z) := by
    exact (div_eq_iff hp).mp rfl
  have hw₀ : w ≠ 0 := by
    intro h
    simp [h] at hw
  have hw₁ : w ≠ 1 := by
    intro h
    rw [h, one_mul] at hrel
    have hz_sq : z ^ 2 = 0 := by linear_combination hrel
    exact (pow_ne_zero 2 hz₀) hz_sq
  let c := z + 1 - w
  have hc : c ^ 2 = w * (w - 1) := by
    unfold c
    linear_combination hrel
  have hc₀ : c ^ 2 ≠ 0 := by
    rw [hc]
    exact mul_ne_zero hw₀ (sub_ne_zero.mpr hw₁)
  obtain ⟨u, hu, hulim⟩ := unit_roots_tendsto hw
  let s : ℕ → ℂ := fun k => (u k * (u k - 1) / c ^ 2) ^ (2⁻¹ : ℂ)
  have hratio : Tendsto (fun k => u k * (u k - 1) / c ^ 2) atTop (𝓝 (1 : ℂ)) := by
    have h := (hulim.mul (hulim.sub_const 1)).div_const (c ^ 2)
    rw [← hc, div_self hc₀] at h
    exact h
  have hs : Tendsto s atTop (𝓝 (1 : ℂ)) := by
    have hcont : ContinuousAt (fun a : ℂ => a ^ (2⁻¹ : ℂ)) 1 :=
      continuousAt_cpow_const Complex.one_mem_slitPlane
    simpa only [s, Function.comp_def, Complex.one_cpow] using hcont.tendsto.comp hratio
  let roots : ℕ → ℂ := fun k => u k - 1 + c * s k
  refine ⟨roots, ?_, ?_⟩
  · intro k
    have hs_sq : s k ^ 2 = u k * (u k - 1) / c ^ 2 := by
      unfold s
      exact Complex.cpow_ofNat_inv_pow _ 2
    have hsq : c ^ 2 * s k ^ 2 = u k * (u k - 1) := by
      rw [hs_sq, mul_div_cancel₀ _ hc₀]
    have hroot : (1 + roots k) ^ 2 = u k * (1 + 2 * roots k) := by
      unfold roots
      linear_combination hsq
    unfold rootValue
    rw [pow_mul, hroot, mul_pow, hu k, one_mul, sub_self, mul_zero]
  · have h := (hulim.sub_const 1).add (hs.const_mul c)
    rw [mul_one, show w - 1 + c = z by dsimp [c]; ring] at h
    exact h

/-- The complete finite root limit set along strictly increasing positive indices. -/
theorem root_limits_iff (z : ℂ) :
    (∃ (indices : ℕ → ℕ) (roots : ℕ → ℂ), StrictMono indices ∧
      (∀ k, 0 < indices k) ∧ (∀ k, rootValue (indices k) (roots k) = 0) ∧
      Tendsto roots atTop (𝓝 z)) ↔
    z = -1 ∨ ‖1 + z‖ ^ 2 = ‖1 + 2 * z‖ := by
  constructor
  · rintro ⟨indices, roots, _, hpos, hroot, hlim⟩
    exact limit_mem_locus hpos hroot hlim
  · intro hz
    have hmono : StrictMono (fun k : ℕ => k + 1) := fun _ _ h => Nat.add_lt_add_right h 1
    rcases hz with rfl | hz
    · exact ⟨fun k => k + 1, fun _ => -1, hmono, fun k => Nat.succ_pos k,
        fun _ => by simp [rootValue], tendsto_const_nhds⟩
    · obtain ⟨roots, hroot, hlim⟩ := locus_root_sequence hz
      exact ⟨fun k => k + 1, roots, hmono, fun k => Nat.succ_pos k, hroot, hlim⟩

end

end D5.S3.Combinatorics.Graph.PendantTheta.RootLimits
