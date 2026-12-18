/- GID: D5/S3/Topology/Measures/PlanarAchievementSquare
   generality: I
   mirror-B: D5/B/S3/Topology/Measures/PlanarAchievementSquare
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The sharp uniform centered square for near-corner planar achievement sets. -/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! Two independent Boolean choices per block give a sharp centered-square guarantee
in any fixed planar coordinates, with the sup norm on the coordinate pair. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter
open scoped Topology

namespace D5.S3.Topology.Measures.PlanarAchievementSquare

noncomputable section

/-- Coordinate space with the product sup norm. -/
public abbrev Plane := ℝ × ℝ

/-- The two indexed terms at every natural-numbered scale. -/
public abbrev Terms := ℕ × Bool → Plane

/-- The signs associated with the two Boolean choices. -/
@[expose] public def sign (b : Bool) : ℝ := if b then 1 else -1

/-- Signed sum of the two terms in a block, using independent signs. -/
@[expose] public def signedBlock (a : Terms) (n : ℕ) (b c : Bool) : Plane :=
  sign b • a (n, false) + sign c • a (n, true)

/-- All four normalized signed block sums lie within the given corner error. -/
@[expose] public def NearCorners (q δ : ℝ) (a : Terms) : Prop :=
  ∀ n b c, ‖(q ^ n)⁻¹ • signedBlock a n b c - (sign b, sign c)‖ ≤ δ

/-- Values of genuine subseries over arbitrary subsets of the two-term indices. -/
@[expose] public def achievement (a : Terms) : Set Plane :=
  {z | ∃ S : Set (ℕ × Bool), HasSum (fun i : S => a i.val) z}

/-- Half the sum of all terms. -/
@[expose] public def center (a : Terms) : Plane := (1 / 2 : ℝ) • ∑' i, a i

private lemma sign_norm (b : Bool) : ‖sign b‖ = 1 := by
  cases b <;> norm_num [sign]

private lemma sign_abs (b : Bool) : |sign b| = 1 := by
  simpa only [Real.norm_eq_abs] using sign_norm b

private lemma signed_norm_summable {a : Terms} (ha : Summable (fun i => ‖a i‖))
    (b c : ℕ → Bool) : Summable (fun n => ‖signedBlock a n (b n) (c n)‖) := by
  have hu := ha.comp_injective (i := fun n : ℕ => (n, false))
    (fun _ _ h => congrArg Prod.fst h)
  have hv := ha.comp_injective (i := fun n : ℕ => (n, true))
    (fun _ _ h => congrArg Prod.fst h)
  refine (hu.add hv).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  exact (norm_add_le _ _).trans_eq (by simp [norm_smul, sign_abs])

private lemma hasSum_block (f : Terms) (hf : Summable f) (z : Plane) :
    HasSum f z ↔ HasSum (fun n => f (n, false) + f (n, true)) z := by
  have h (n : ℕ) : HasSum (fun b => f (n, b)) (f (n, false) + f (n, true)) := by
    simpa [add_comm] using hasSum_fintype (fun b => f (n, b))
  constructor
  · intro hz
    exact hz.prod_fiberwise h
  · intro hz
    exact (hz.unique (hf.hasSum.prod_fiberwise h)) ▸ hf.hasSum

private lemma mem_achievement_iff_signed {a : Terms} (ha : Summable (fun i => ‖a i‖))
    (x : Plane) :
    x ∈ achievement a ↔
      ∃ b c : ℕ → Bool, HasSum (fun n => signedBlock a n (b n) (c n))
        ((2 : ℝ) • (x - center a)) := by
  classical
  let chosen (b c : ℕ → Bool) : Set (ℕ × Bool) :=
    {i | (if i.2 then c i.1 else b i.1) = true}
  have bridge (b c : ℕ → Bool) :
      HasSum (fun i : chosen b c => a i.val) x ↔
        HasSum (fun n => signedBlock a n (b n) (c n)) ((2 : ℝ) • (x - center a)) := by
    let f : Terms := (chosen b c).indicator a
    have hf : Summable f := ha.of_norm.indicator _
    have he (n : ℕ) : signedBlock a n (b n) (c n) =
        (2 : ℝ) • (f (n, false) + f (n, true)) -
          (a (n, false) + a (n, true)) := by
      cases hb : b n <;> cases hc : c n <;>
        simp [f, chosen, signedBlock, sign, hb, hc] <;> module
    have ht := (hasSum_block a ha.of_norm _).mp ha.of_norm.hasSum
    have hs := ((hasSum_block f hf _).mp hf.hasSum).const_smul (2 : ℝ) |>.sub ht
    change HasSum (a ∘ Subtype.val) x ↔ _
    rw [hasSum_subtype_iff_indicator]
    change HasSum f x ↔ _
    constructor
    · intro hx
      have h := (((hasSum_block f hf _).mp hx).const_smul (2 : ℝ)).sub ht
      convert h using 1
      · exact funext he
      · unfold center
        module
    · intro hx
      have hval := hx.unique (hs.congr_fun he)
      have heq : x = ∑' i, f i := by
        apply (smul_right_injective Plane (by norm_num : (2 : ℝ) ≠ 0))
        rw [smul_sub] at hval
        have htwo : (2 : ℝ) • center a = ∑' i, a i := by
          unfold center
          module
        rw [htwo] at hval
        exact sub_left_inj.mp hval
      exact heq ▸ hf.hasSum
  constructor
  · rintro ⟨S, hS⟩
    let b : ℕ → Bool := fun n => decide ((n, false) ∈ S)
    let c : ℕ → Bool := fun n => decide ((n, true) ∈ S)
    have hchosen : chosen b c = S := by
      ext ⟨n, i⟩
      cases i <;> simp [chosen, b, c]
    exact ⟨b, c, (bridge b c).mp (hchosen.symm ▸ hS)⟩
  · rintro ⟨b, c, hbc⟩
    exact ⟨chosen b c, (bridge b c).mpr hbc⟩

private lemma summable_norm_of_nearCorners {q δ : ℝ} (hq : 0 < q) (hq1 : q < 1)
    {a : Terms} (ha : NearCorners q δ a) : Summable (fun i => ‖a i‖) := by
  have boundSigned (n : ℕ) (b c : Bool) : ‖signedBlock a n b c‖ ≤ (1 + δ) * q ^ n := by
    have hnorm : ‖(q ^ n)⁻¹ • signedBlock a n b c‖ ≤ 1 + δ := by
      calc
        _ ≤ ‖(q ^ n)⁻¹ • signedBlock a n b c - (sign b, sign c)‖ +
            ‖((sign b, sign c) : Plane)‖ := by
          simpa only [add_comm] using norm_le_insert' ((q ^ n)⁻¹ • signedBlock a n b c)
            ((sign b, sign c) : Plane)
        _ ≤ _ := by simpa only [Prod.norm_mk, sign_norm, max_self, add_comm] using
          add_le_add_left (ha n b c) 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← div_eq_inv_mul] at hnorm
    exact (div_le_iff₀ (pow_pos hq n)).mp hnorm
  have boundTerm (n : ℕ) (b : Bool) : ‖a (n, b)‖ ≤ (1 + δ) * q ^ n := by
    have he (b : Bool) : a (n, b) = (1 / 2 : ℝ) •
        (signedBlock a n true true -
          (if b then signedBlock a n true false else signedBlock a n false true)) := by
      cases b <;> simp [signedBlock, sign] <;> module
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    have h₂ : ‖(if b then signedBlock a n true false else signedBlock a n false true)‖ ≤
        (1 + δ) * q ^ n := by
      cases b
      · simpa only [Bool.false_eq_true, ite_false] using boundSigned n false true
      · simpa only [ite_true] using boundSigned n true false
    have h₁ := norm_sub_le (signedBlock a n true true)
      (if b then signedBlock a n true false else signedBlock a n false true)
    linarith [boundSigned n true true]
  refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  refine ((summable_geometric_of_lt_one hq.le hq1).mul_left (2 * (1 + δ))).of_nonneg_of_le
    (fun n => tsum_nonneg (fun _ => norm_nonneg _)) fun n => ?_
  rw [tsum_fintype, Fintype.sum_bool]
  linarith [boundTerm n false, boundTerm n true]

private lemma corner_bound {R x : ℝ} (hR : 2 ≤ R) (hx : ‖x‖ ≤ R) :
    ∃ b : Bool, ‖x - sign b‖ ≤ R - 1 := by
  rw [Real.norm_eq_abs, abs_le] at hx
  by_cases hx0 : 0 ≤ x
  · refine ⟨true, ?_⟩
    simp only [sign, ite_true, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · refine ⟨false, ?_⟩
    simp only [sign, Bool.false_eq_true, ite_false, Real.norm_eq_abs, abs_le]
    constructor <;> linarith

private lemma signed_hasSum_of_norm_le {q δ R : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hR : 2 ≤ R) (hstep : R - 1 + δ = q * R)
    {a : Terms} (ha : NearCorners q δ a) (habs : Summable (fun i => ‖a i‖))
    (x : Plane) (hx : ‖x‖ ≤ R) :
    ∃ b c : ℕ → Bool, HasSum (fun n => signedBlock a n (b n) (c n)) x := by
  let Box := {y : Plane // ‖y‖ ≤ R}
  have step (n : ℕ) (z : Box) :
      ∃ b c : Bool, ‖z.val - (q ^ n)⁻¹ • signedBlock a n b c‖ ≤ q * R := by
    obtain ⟨b, hb⟩ := corner_bound hR (norm_prod_le_iff.mp z.property).1
    obtain ⟨c, hc⟩ := corner_bound hR (norm_prod_le_iff.mp z.property).2
    refine ⟨b, c, ?_⟩
    have hcorner : ‖z.val - ((sign b, sign c) : Plane)‖ ≤ R - 1 :=
      norm_prod_le_iff.mpr ⟨hb, hc⟩
    calc
      _ ≤ ‖z.val - ((sign b, sign c) : Plane)‖ +
          ‖(q ^ n)⁻¹ • signedBlock a n b c - (sign b, sign c)‖ := by
        simpa only [norm_sub_rev ((sign b, sign c) : Plane)] using
          norm_sub_le_norm_sub_add_norm_sub z.val ((sign b, sign c) : Plane)
            ((q ^ n)⁻¹ • signedBlock a n b c)
      _ ≤ _ := hstep ▸ add_le_add hcorner (ha n b c)
  choose b c hbc using step
  let next (n : ℕ) (z : Box) : Box :=
    ⟨q⁻¹ • (z.val - (q ^ n)⁻¹ • signedBlock a n (b n z) (c n z)), by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hq.le), ← div_eq_inv_mul]
      exact (div_le_iff₀ hq).mpr (by simpa [mul_comm] using hbc n z)⟩
  let residual : ℕ → Box := Nat.rec ⟨x, hx⟩ next
  let digit (n : ℕ) := signedBlock a n (b n (residual n)) (c n (residual n))
  have advance (n : ℕ) : q ^ n • (residual n).val =
      digit n + q ^ (n + 1) • (residual (n + 1)).val := by
    change q ^ n • (residual n).val =
      digit n + q ^ (n + 1) • (q⁻¹ • ((residual n).val - (q ^ n)⁻¹ • digit n))
    rw [smul_smul, pow_succ, mul_inv_cancel_right₀ hq.ne', smul_sub, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero n hq.ne'), one_smul]
    abel
  have telescope (n : ℕ) : (∑ k ∈ Finset.range n, digit k) =
      x - q ^ n • (residual n).val := by
    induction n with
    | zero => simp [residual]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, advance n]
      abel
  have vanish : Tendsto (fun n => q ^ n • (residual n).val) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => q ^ n * R)
    · intro n
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq.le n)]
      exact mul_le_mul_of_nonneg_left (residual n).property (pow_nonneg hq.le n)
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).mul_const R
  refine ⟨fun n => b n (residual n), fun n => c n (residual n), ?_⟩
  apply (hasSum_iff_tendsto_nat_of_summable_norm (signed_norm_summable habs _ _)).mpr
  simpa only [digit, sub_zero] using ((tendsto_const_nhds.sub vanish).congr (fun n => (telescope n).symm))

private def axial (q : ℝ) (w : ℕ → ℝ) : Terms
  | (n, false) => (q ^ n * w n, 0)
  | (n, true) => (0, q ^ n * w n)

private lemma axial_signed_fst (q : ℝ) (w : ℕ → ℝ) (n : ℕ) (b c : Bool) :
    (signedBlock (axial q w) n b c).1 = sign b * (q ^ n * w n) := by
  simp [signedBlock, axial]

private lemma axial_nearCorners {q δ : ℝ} (hq : 0 < q) {w : ℕ → ℝ}
    (hw : ∀ n, |w n - 1| ≤ δ) : NearCorners q δ (axial q w) := by
  intro n b c
  have hqpow : q ^ n ≠ 0 := pow_ne_zero _ hq.ne'
  have hmul (s : ℝ) : (q ^ n)⁻¹ * (s * (q ^ n * w n)) - s = s * (w n - 1) := by
    field_simp
  change max ‖(q ^ n)⁻¹ * (sign b * (q ^ n * w n) + sign c * 0) - sign b‖
    ‖(q ^ n)⁻¹ * (sign b * 0 + sign c * (q ^ n * w n)) - sign c‖ ≤ δ
  simp only [mul_zero, add_zero, zero_add, hmul, norm_mul, Real.norm_eq_abs,
    sign_abs, one_mul, max_self, hw n]

private lemma axial_signed_fst_bound {q : ℝ} {w : ℕ → ℝ} (b c : ℕ → Bool)
    {z : Plane} (hz : HasSum (fun n => signedBlock (axial q w) n (b n) (c n)) z)
    {g : ℕ → ℝ} (hg : Summable g) (h : ∀ n, |q ^ n * w n| ≤ g n) :
    |z.1| ≤ ∑' n, g n := by
  have hfst : HasSum (fun n => (signedBlock (axial q w) n (b n) (c n)).1) z.1 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasSum hz
  have hnorm (n : ℕ) : ‖(signedBlock (axial q w) n (b n) (c n)).1‖ ≤ g n := by
    rw [axial_signed_fst, norm_mul, sign_norm, one_mul, Real.norm_eq_abs]
    exact h n
  have hs := hg.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm
  rw [← Real.norm_eq_abs, ← hfst.tsum_eq]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hnorm hg)

private lemma center_missing {q δ : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1)
    (hδ : 2 * q - 1 < δ) :
    ∃ a : Terms, NearCorners q δ a ∧ center a ∉ achievement a := by
  have hq0 : 0 < q := by linarith
  let d := min δ q
  have hd : 2 * q - 1 < d := lt_min hδ (by linarith)
  have hd0 : 0 ≤ d := by linarith
  have hd1 : d < 1 := (min_le_right _ _).trans_lt hq1
  let w : ℕ → ℝ := fun n => if n = 0 then 1 + d else 1 - d
  let a := axial q w
  have ha : NearCorners q δ a := axial_nearCorners hq0 (w := w) (by
    intro n
    have hdd : d ≤ δ := min_le_left _ _
    cases n with
    | zero =>
      change |1 + d - 1| ≤ δ
      rw [show 1 + d - 1 = d by ring, abs_of_nonneg hd0]
      exact hdd
    | succ n =>
      change |1 - d - 1| ≤ δ
      rw [show 1 - d - 1 = -d by ring, abs_neg, abs_of_nonneg hd0]
      exact hdd)
  refine ⟨a, ha, fun hc => ?_⟩
  have habs := summable_norm_of_nearCorners hq0 hq1 ha
  obtain ⟨b, c, hs⟩ := (mem_achievement_iff_signed habs _).mp hc
  have hf : HasSum (fun n => (signedBlock a n (b n) (c n)).1) 0 := by
    simpa using (ContinuousLinearMap.fst ℝ ℝ ℝ).hasSum hs
  let f : ℕ → ℝ := fun n => (signedBlock a n (b n) (c n)).1
  let g : ℕ → ℝ := fun n => q ^ n * (q * (1 - d))
  have hg := (hasSum_geometric_of_lt_one hq0.le hq1).mul_right (q * (1 - d))
  have hnorm (n : ℕ) : ‖f (n + 1)‖ ≤ g n := by
    simp [f, a, axial_signed_fst, norm_mul, Real.norm_eq_abs, sign_abs,
      w, abs_of_nonneg, hq0.le, hd1.le, g, pow_succ, mul_assoc]
  have hsum := hg.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm
  have htail := (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hnorm hg.summable)
  have hhead : ‖f 0‖ = 1 + d := by
    simp [f, a, axial_signed_fst, w, norm_mul, Real.norm_eq_abs, sign_abs,
      abs_of_nonneg (by linarith : 0 ≤ 1 + d)]
  have he := hf.summable.tsum_eq_zero_add
  rw [hf.tsum_eq] at he
  change 0 = f 0 + ∑' n, f (n + 1) at he
  have ht : (∑' n, f (n + 1)) = -f 0 := by linarith
  rw [ht, norm_neg, hhead, hg.tsum_eq] at htail
  rw [← div_eq_inv_mul] at htail
  have := (le_div_iff₀ (sub_pos.mpr hq1)).mp htail
  nlinarith

private lemma radius_bound {q δ r : ℝ} (hq : 0 < q) (hq1 : q < 1) (hδ : 0 ≤ δ)
    (hδq : δ ≤ 2 * q - 1) (hr : 0 ≤ r)
    (h : ∀ a : Terms, NearCorners q δ a → Metric.closedBall (center a) r ⊆ achievement a) :
    r ≤ (1 - δ) / (2 * (1 - q)) := by
  let a := axial q (fun _ => 1 - δ)
  have ha : NearCorners q δ a := axial_nearCorners hq (w := fun _ => 1 - δ) (by
    intro n
    rw [show 1 - δ - 1 = -δ by ring, abs_neg, abs_of_nonneg hδ])
  let x : Plane := center a + (r, 0)
  have hx : x ∈ Metric.closedBall (center a) r := by
    simp [Metric.mem_closedBall, dist_eq_norm, x, add_sub_cancel_left,
      Real.norm_eq_abs, abs_of_nonneg hr, hr]
  obtain ⟨b, c, hs⟩ := (mem_achievement_iff_signed (summable_norm_of_nearCorners hq hq1 ha) _).mp
    (h a ha hx)
  have hg := (hasSum_geometric_of_lt_one hq.le hq1).mul_right (1 - δ)
  have hb := axial_signed_fst_bound b c hs hg.summable fun n =>
    (abs_of_nonneg (mul_nonneg (pow_nonneg hq.le n) (by linarith))).le
  have he : ((2 : ℝ) • (x - center a)).1 = 2 * r := by simp [x]
  rw [he, abs_of_nonneg (by positivity), hg.tsum_eq, ← div_eq_inv_mul] at hb
  apply (le_div_iff₀ (by positivity : 0 < 2 * (1 - q))).mpr
  have := (le_div_iff₀ (sub_pos.mpr hq1)).mp hb
  nlinarith

/-- Absolute convergence and the exact uniform range of nonnegative centered radii. -/
public theorem uniform_centered_square (q δ : ℝ) (hq : 1 / 2 < q) (hq1 : q < 1)
    (hδ : 0 ≤ δ) :
    (∀ a : Terms, NearCorners q δ a → Summable (fun i => ‖a i‖)) ∧
      ∀ r : ℝ, 0 ≤ r →
        ((∀ a : Terms, NearCorners q δ a → Metric.closedBall (center a) r ⊆ achievement a) ↔
          δ ≤ 2 * q - 1 ∧ r ≤ (1 - δ) / (2 * (1 - q))) := by
  have hq0 : 0 < q := by linarith
  refine ⟨fun a ha => summable_norm_of_nearCorners hq0 hq1 ha, fun r hr => ⟨?_, ?_⟩⟩
  · intro h
    have hδq : δ ≤ 2 * q - 1 := by
      by_contra! hgt
      obtain ⟨a, ha, hm⟩ := center_missing hq hq1 hgt
      exact hm (h a ha (Metric.mem_closedBall_self hr))
    exact ⟨hδq, radius_bound hq0 hq1 hδ hδq hr h⟩
  · rintro ⟨hδq, hrmax⟩ a ha x hx
    let R := (1 - δ) / (1 - q)
    have hR : 2 ≤ R := (le_div_iff₀ (sub_pos.mpr hq1)).mpr (by linarith)
    have hR_eq : R * (1 - q) = 1 - δ := by
      exact div_mul_cancel₀ _ (sub_ne_zero.mpr hq1.ne')
    have hstep : R - 1 + δ = q * R := by nlinarith
    have hnorm : ‖(2 : ℝ) • (x - center a)‖ ≤ R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      have hx' : ‖x - center a‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      have hbound := (le_div_iff₀ (by positivity : 0 < 2 * (1 - q))).mp hrmax
      have hle : 2 * r ≤ R := (le_div_iff₀ (sub_pos.mpr hq1)).mpr (by nlinarith)
      exact (mul_le_mul_of_nonneg_left hx' (by norm_num)).trans hle
    have habs := summable_norm_of_nearCorners hq0 hq1 ha
    exact (mem_achievement_iff_signed habs x).mpr
      (signed_hasSum_of_norm_le hq0 hq1 hR hstep ha habs _ hnorm)

end

end D5.S3.Topology.Measures.PlanarAchievementSquare
