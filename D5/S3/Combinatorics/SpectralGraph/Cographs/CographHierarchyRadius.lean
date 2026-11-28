/- GID: D5/S3/Combinatorics/SpectralGraph/Cographs/CographHierarchyRadius
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Cographs/CographHierarchyRadius
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.Normed.Group.FunctionSeries]
   utility: none
   digest: Boundary convergence, strict radius gain, and vanishing singleton proportions. -/

import D5.S3.Combinatorics.SpectralGraph.Cographs.CographHierarchySeries
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Convergence radius of the unlabeled hierarchy series -/

open Filter Set
open scoped Topology

namespace D5.S3.Combinatorics.SpectralGraph.NormalizedCographCotree

noncomputable section

private abbrev weightTerm (F : ℕ → Type) (x : ℝ) (n : ℕ) : ℝ :=
  (Nat.card (F n) : ℝ) * x ^ n

private abbrev cycleTail (F : ℕ → Type) (x : ℝ) : ℝ :=
  ∑' k, rootCycleTerm (gradedSeries F) x k

private theorem weightTerm_nonneg (F : ℕ → Type) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ weightTerm F x n :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _)

private theorem weightTerm_mono (F : ℕ → Type) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (n : ℕ) : weightTerm F x n ≤ weightTerm F y n :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy _) (Nat.cast_nonneg _)

private theorem summable_at_le (F : ℕ → Type) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : Summable (weightTerm F y)) : Summable (weightTerm F x) :=
  hy.of_nonneg_of_le (weightTerm_nonneg F hx) (weightTerm_mono F hx hxy)

private theorem series_nonneg (F : ℕ → Type) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ gradedSeries F x :=
  tsum_nonneg (weightTerm_nonneg F hx)

private theorem series_mono (F : ℕ → Type) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : Summable (weightTerm F y)) : gradedSeries F x ≤ gradedSeries F y :=
  (summable_at_le F hx hxy hy).tsum_le_tsum (weightTerm_mono F hx hxy) hy

private theorem continuousOn_gradedSeries (F : ℕ → Type) {b : ℝ}
    (hb : Summable (weightTerm F b)) : ContinuousOn (gradedSeries F) (Icc 0 b) :=
  continuousOn_tsum (fun n => (continuous_const.mul (continuous_id.pow n)).continuousOn) hb
    (fun n x hx => by
      rw [Real.norm_of_nonneg (weightTerm_nonneg F hx.1 n)]
      exact weightTerm_mono F hx.1 hx.2 n)

private theorem tail_nonneg (F : ℕ → Type) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ cycleTail F x :=
  tsum_nonneg fun k => div_nonneg (series_nonneg F (pow_nonneg hx _)) (by positivity)

private theorem pow_cycle_le_sq {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    x ^ (k + 2) ≤ x ^ 2 :=
  pow_le_pow_of_le_one hx hx1 (by omega)

private theorem continuousOn_cycleTail (F : ℕ → Type) (hzero : Nat.card (F 0) = 0)
    {b : ℝ} (hb : 0 ≤ b) (hb1 : b < 1) (hs : Summable (weightTerm F (b ^ 2))) :
    ContinuousOn (cycleTail F) (Icc 0 b) ∧
      ∀ x ∈ Icc 0 b, Summable (rootCycleTerm (gradedSeries F) x) := by
  have hgeom : Summable (fun k : ℕ => gradedSeries F (b ^ 2) * b ^ k) :=
    (summable_geometric_of_lt_one hb hb1).mul_left _
  have hboundNorm (k : ℕ) (x : ℝ) (hx : x ∈ Icc 0 b) :
      ‖rootCycleTerm (gradedSeries F) x k‖ ≤ gradedSeries F (b ^ 2) * b ^ k := by
    have hpow : x ^ (k + 2) ≤ b ^ 2 :=
      (pow_le_pow_left₀ hx.1 hx.2 _).trans (pow_cycle_le_sq hb hb1.le _)
    have hsx := summable_at_le F (pow_nonneg hx.1 _) hpow hs
    have hbound : gradedSeries F (x ^ (k + 2)) ≤ gradedSeries F (b ^ 2) * b ^ k := by
      change (∑' n, weightTerm F (x ^ (k + 2)) n) ≤ (∑' n, weightTerm F (b ^ 2) n) * b ^ k
      rw [← tsum_mul_right]
      apply hsx.tsum_le_tsum _ (hs.mul_right _)
      intro n
      cases n with
      | zero => simp [weightTerm, hzero]
      | succ n =>
        change weightTerm F (x ^ (k + 2)) (n + 1) ≤ weightTerm F (b ^ 2) (n + 1) * b ^ k
        calc
          _ ≤ weightTerm F (b ^ (k + 2)) (n + 1) :=
            weightTerm_mono F (pow_nonneg hx.1 _) (pow_le_pow_left₀ hx.1 hx.2 _) _
          _ = weightTerm F (b ^ 2) (n + 1) * (b ^ k) ^ (n + 1) := by
            simp only [weightTerm, pow_add, mul_pow]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (by simpa only [pow_one] using
              (pow_le_pow_of_le_one (pow_nonneg hb k) (pow_le_one₀ hb hb1.le)
                (Nat.succ_pos n)))
            (weightTerm_nonneg F (pow_nonneg hb _) _)
    unfold rootCycleTerm
    rw [Real.norm_of_nonneg (div_nonneg (series_nonneg F (pow_nonneg hx.1 _)) (by positivity))]
    exact (div_le_self (series_nonneg F (pow_nonneg hx.1 _))
      (show (1 : ℝ) ≤ (k : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) k])).trans hbound
  refine ⟨continuousOn_tsum ?_ hgeom hboundNorm, fun x hx => hgeom.of_norm_bounded
    (fun k => hboundNorm k x hx)⟩
  intro k
  apply ContinuousOn.div_const
  apply (continuousOn_gradedSeries F hs).comp ((continuous_id.pow (k + 2)).continuousOn)
  intro x hx
  exact ⟨pow_nonneg hx.1 _, (pow_le_pow_left₀ hx.1 hx.2 _).trans (pow_cycle_le_sq hb hb1.le k)⟩

private theorem avoiding_count_le (pattern n : ℕ) :
    Nat.card (AvoidingHierarchy pattern n) ≤ Nat.card (HierarchyClass n) :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

private theorem avoiding_summable (pattern : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hs : Summable (weightTerm HierarchyClass x)) :
    Summable (weightTerm (AvoidingHierarchy pattern) x) :=
  hs.of_nonneg_of_le (weightTerm_nonneg _ hx) fun n =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast avoiding_count_le pattern n) (pow_nonneg hx _)

private theorem avoiding_series_lt {m : ℕ} (p : HierarchyClass m) {x : ℝ} (hx : 0 < x)
    (hs : Summable (weightTerm HierarchyClass x)) :
    gradedSeries (AvoidingHierarchy p.val) x < gradedSeries HierarchyClass x := by
  apply Summable.tsum_lt_tsum (i := m) _ _ (avoiding_summable p.val hx.le hs) hs
  · intro n
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (avoiding_count_le p.val n))
      (pow_nonneg hx.le _)
  · apply mul_lt_mul_of_pos_right _ (pow_pos hx _)
    let : Nonempty (HierarchyClass m) := ⟨p⟩
    have hp := Nat.card_pos (α := HierarchyClass m)
    have h := avoidingHierarchy_card_same_grade p
    have hl : Nat.card (AvoidingHierarchy p.val m) < Nat.card (HierarchyClass m) := by omega
    exact_mod_cast hl

private theorem total_series_le_two {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1)
    (hs : Summable (weightTerm HierarchyClass x)) : gradedSeries HierarchyClass x ≤ 2 := by
  obtain ⟨_, he⟩ := hierarchy_root_series hx hx1 hs
  have h0 := series_nonneg HierarchyClass hx
  have he' := Real.exp_le_exp_of_le (x := gradedSeries HierarchyClass x)
    (le_add_of_nonneg_right (tail_nonneg HierarchyClass hx))
  have hq := Real.quadratic_le_exp_of_nonneg h0
  by_contra! h
  nlinarith [mul_pos (show 0 < gradedSeries HierarchyClass x by linarith)
    (show 0 < gradedSeries HierarchyClass x - 2 by linarith)]

private theorem total_does_not_converge_at_nine_tenths :
    ¬ Summable (weightTerm HierarchyClass (9 / 10)) := by
  intro hs
  have hl (n : ℕ) (hn : 0 < n) : (9 / 10 : ℝ) ^ n ≤ weightTerm HierarchyClass (9 / 10) n := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ Nat.card (HierarchyClass n) by exact_mod_cast hierarchy_count_pos hn)
      (show 0 ≤ (9 / 10 : ℝ) ^ n by positivity)
  have ht := hs.sum_le_tsum ({1, 2, 3} : Finset ℕ) (fun n _ => weightTerm_nonneg _ (by norm_num) n)
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, or_self,
    not_false_eq_true, Finset.sum_singleton, show (2 : ℕ) ≠ 3 by decide,
    show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 3 by decide] at ht
  norm_num at ht
  have hu := total_series_le_two (x := 9 / 10) (by norm_num) (by norm_num) hs
  have h1 := hl 1 (by decide)
  have h2 := hl 2 (by decide)
  have h3 := hl 3 (by decide)
  norm_num at h1 h2 h3
  change _ ≤ gradedSeries HierarchyClass (9 / 10) at ht
  linarith

/-- Supremum of the nonnegative real convergence set of the total hierarchy series. -/
def hierarchyRadius : ℝ :=
  sSup {x : ℝ | 0 ≤ x ∧ Summable (fun n => (Nat.card (HierarchyClass n) : ℝ) * x ^ n)}

private theorem convergence_le_nine_tenths {x : ℝ}
    (hx : Summable (weightTerm HierarchyClass x)) : x ≤ 9 / 10 := by
  by_contra! h
  exact total_does_not_converge_at_nine_tenths (summable_at_le _ (by norm_num) h.le hx)

private theorem convergence_bdd :
    BddAbove {x : ℝ | 0 ≤ x ∧ Summable (weightTerm HierarchyClass x)} := by
  exact ⟨9 / 10, fun _ hx => convergence_le_nine_tenths hx.2⟩

private theorem boundary_convergence {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hs₀ : Summable (weightTerm HierarchyClass x₀)) :
    0 < hierarchyRadius ∧ hierarchyRadius < 1 ∧
      (∀ x ∈ Ioo 0 hierarchyRadius, Summable (weightTerm HierarchyClass x)) ∧
      Summable (weightTerm HierarchyClass hierarchyRadius) := by
  have hmem : x₀ ∈ {x : ℝ | 0 ≤ x ∧ Summable (weightTerm HierarchyClass x)} := ⟨hx₀.le, hs₀⟩
  have hne := Set.nonempty_of_mem hmem
  have hr0 : 0 < hierarchyRadius := hx₀.trans_le (le_csSup convergence_bdd hmem)
  have hr1 : hierarchyRadius < 1 :=
    (csSup_le hne (fun x hx => convergence_le_nine_tenths hx.2)).trans_lt (by norm_num)
  have hbelow (x : ℝ) (hx : x ∈ Ioo 0 hierarchyRadius) :
      Summable (weightTerm HierarchyClass x) := by
    obtain ⟨y, hy, hxy⟩ := (lt_csSup_iff convergence_bdd hne).mp hx.2
    exact summable_at_le HierarchyClass hx.1.le hxy.le hy.2
  refine ⟨hr0, hr1, hbelow, summable_of_sum_range_le (c := 2) (weightTerm_nonneg _ hr0.le) ?_⟩
  intro N
  have hp : Continuous (fun x : ℝ => ∑ n ∈ Finset.range N, weightTerm HierarchyClass x n) :=
    continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_id.pow n)
  apply le_of_tendsto (hp.continuousAt.continuousWithinAt (s := Iio hierarchyRadius))
  filter_upwards [Ioo_mem_nhdsLT hr0] with x hx
  have hs := hbelow x hx
  exact (hs.sum_le_tsum _ (fun n _ => weightTerm_nonneg _ hx.1.le n)).trans
    (total_series_le_two hx.1.le (hx.2.trans hr1) hs)

private theorem total_slope_le_two {b : ℝ} (hb : 0 < b) (hb1 : b < 1)
    (hsb : Summable (weightTerm HierarchyClass b)) {x : ℝ} (hx : x ∈ Ioo 0 b) :
    2 * gradedSeries HierarchyClass x + 1 - x ≤ 2 := by
  let H := gradedSeries HierarchyClass
  let R := cycleTail HierarchyClass
  have hsx := summable_at_le HierarchyClass hx.1.le hx.2.le hsb
  obtain ⟨hsRx, hE⟩ := hierarchy_root_series hx.1.le (hx.2.trans hb1) hsx
  obtain ⟨hsRb, hEb⟩ := hierarchy_root_series hb.le hb1 hsb
  have hR : R x ≤ R b := by
    apply hsRx.tsum_le_tsum _ hsRb
    intro k
    unfold rootCycleTerm
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact series_mono HierarchyClass (pow_nonneg hx.1.le _)
      (pow_le_pow_left₀ hx.1.le hx.2.le _)
      (summable_at_le HierarchyClass (pow_nonneg hb.le _)
        (by simpa only [pow_one] using
          pow_le_pow_of_le_one hb.le hb1.le (show 1 ≤ k + 2 by omega)) hsb)
  have hH : H x < H b := by
    apply Summable.tsum_lt_tsum (i := 1) (weightTerm_mono _ hx.1.le hx.2.le) _ hsx hsb
    have hc : (0 : ℝ) < Nat.card (HierarchyClass 1) := by
      exact_mod_cast hierarchy_count_pos Nat.one_pos
    simpa only [weightTerm, pow_one] using mul_lt_mul_of_pos_left hx.2 hc
  have hdiff : Real.exp (H x + R x) * (1 + (H b - H x)) ≤ Real.exp (H b + R b) := calc
    _ ≤ Real.exp (H x + R x) * Real.exp (H b - H x) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (H b - H x)]) (Real.exp_nonneg _)
    _ ≤ _ := by rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
  change 2 * H x + 1 - x = Real.exp (H x + R x) at hE
  change 2 * H b + 1 - b = Real.exp (H b + R b) at hEb
  rw [← hE, ← hEb] at hdiff
  by_contra! h
  change 2 < 2 * H x + 1 - x at h
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hH), hx.2]

private theorem total_boundary_slope {b : ℝ} (hb : 0 < b) (hb1 : b < 1)
    (hs : Summable (weightTerm HierarchyClass b)) :
    Real.exp (gradedSeries HierarchyClass b + cycleTail HierarchyClass b) ≤ 2 := by
  rw [← (hierarchy_root_series hb.le hb1 hs).2]
  have hcont := continuousOn_gradedSeries HierarchyClass hs b ⟨hb.le, le_rfl⟩
  have hf : ContinuousWithinAt (fun x => 2 * gradedSeries HierarchyClass x + 1 - x)
      (Icc 0 b) b :=
    ((continuousWithinAt_const.mul hcont).add continuousWithinAt_const).sub
      continuous_id.continuousWithinAt
  have hfilter : 𝓝[<] b ≤ 𝓝[Icc 0 b] b :=
    le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsLT hb) Ioo_subset_Icc_self))
  apply le_of_tendsto (hf.mono_left hfilter)
  filter_upwards [Ioo_mem_nhdsLT hb] with x hx
  exact total_slope_le_two hb hb1 hs hx

private theorem partial_nonneg (F : ℕ → Type) (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ gradedPartial F N x :=
  Finset.sum_nonneg fun n _ => weightTerm_nonneg F hx n

private theorem partial_le_series (F : ℕ → Type) (N : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hs : Summable (weightTerm F x)) : gradedPartial F N x ≤ gradedSeries F x :=
  hs.sum_le_tsum _ fun n _ => weightTerm_nonneg F hx n

private theorem partial_mono_cutoff (F : ℕ → Type) {M N : ℕ} (hMN : M ≤ N)
    {x : ℝ} (hx : 0 ≤ x) : gradedPartial F M x ≤ gradedPartial F N x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN)
    (fun n _ _ => weightTerm_nonneg F hx n)

private theorem continuous_partial (F : ℕ → Type) (N : ℕ) :
    Continuous (gradedPartial F N) :=
  continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_id.pow n)

private theorem hierarchy_count_zero : Nat.card (HierarchyClass 0) = 0 := by
  let : IsEmpty (HierarchyClass 0) := ⟨fun t => (Nat.lt_irrefl _) t.property.positive⟩
  exact Nat.card_of_isEmpty

private theorem partial_cycle_le (F : ℕ → Type) (hzero : Nat.card (F 0) = 0) (N : ℕ)
    {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (k : ℕ) :
    rootCycleTerm (gradedPartial F N) x k ≤ gradedPartial F N x * x ^ (k + 1) := by
  have hq : 0 ≤ gradedPartial F N (x ^ (k + 2)) :=
    partial_nonneg F N (pow_nonneg hx _)
  refine (div_le_self hq (show (1 : ℝ) ≤ (k : ℝ) + 2 by
    linarith [Nat.cast_nonneg (α := ℝ) k])).trans ?_
  rw [gradedPartial, gradedPartial, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro n _
  cases n with
  | zero => simp [hzero]
  | succ n =>
    have hp : x ^ (k + 1) ≤ 1 := pow_le_one₀ hx hx1.le
    calc
      _ = (Nat.card (F (n + 1)) : ℝ) * x ^ (n + 1) * (x ^ (k + 1)) ^ (n + 1) := by
        change (Nat.card (F (n + 1)) : ℝ) * (x ^ (k + 2)) ^ (n + 1) = _
        have he : x ^ (k + 2) = x * x ^ (k + 1) := pow_succ' _ _
        rw [he, mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa only [pow_one] using
          pow_le_pow_of_le_one (pow_nonneg hx _) hp (Nat.succ_pos n)) (by positivity)

private theorem partial_cycle_summable (F : ℕ → Type) (hzero : Nat.card (F 0) = 0) (N : ℕ)
    {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    Summable (rootCycleTerm (gradedPartial F N) x) := by
  have hg := (summable_geometric_of_lt_one hx hx1).mul_left (gradedPartial F N x * x)
  apply hg.of_nonneg_of_le (fun _ => div_nonneg (partial_nonneg F N (pow_nonneg hx _))
    (by positivity))
  intro k
  change rootCycleTerm (gradedPartial F N) x k ≤ (gradedPartial F N x * x) * x ^ k
  rw [mul_assoc, ← pow_succ']
  exact partial_cycle_le F hzero N hx hx1 k

private theorem exp_sub_monotone {C y Y : ℝ} (hC : 0 ≤ C) (hy : 0 ≤ y) (hyY : y ≤ Y) :
    Real.exp (y + C) - y ≤ Real.exp (Y + C) - Y := by
  have h₁ := Real.one_le_exp (add_nonneg hy hC)
  have h₂ : Real.exp (y + C) * (1 + (Y - y)) ≤ Real.exp (Y + C) := calc
    _ ≤ Real.exp (y + C) * Real.exp (Y - y) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (Y - y)]) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add, show y + C + (Y - y) = Y + C by ring]
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hyY)]

private theorem total_small_convergence :
    Summable (weightTerm HierarchyClass (1 / 16)) := by
  let x : ℝ := 1 / 16
  have hx : 0 ≤ x := by norm_num [x]
  have hx1 : x < 1 := by norm_num [x]
  have hbound (N : ℕ) : gradedPartial HierarchyClass (N + 1) x ≤ 1 / 4 := by
    induction N with
    | zero => norm_num [gradedPartial, hierarchy_count_zero]
    | succ N ih =>
      let H := gradedPartial HierarchyClass (N + 1)
      let R := ∑' k, rootCycleTerm H x k
      have hH : 0 ≤ H x := partial_nonneg _ _ hx
      have hs := partial_cycle_summable _ hierarchy_count_zero (N + 1) hx hx1
      have hR0 : 0 ≤ R := tsum_nonneg fun k =>
        div_nonneg (partial_nonneg _ _ (pow_nonneg hx _)) (by positivity)
      have hR : R ≤ 1 / 60 := by
        have hg := (summable_geometric_of_lt_one hx hx1).mul_left (H x * x)
        have hl : R ≤ ∑' k : ℕ, (H x * x) * x ^ k := by
          apply hs.tsum_le_tsum _ hg
          intro k
          rw [mul_assoc, ← pow_succ']
          exact partial_cycle_le _ hierarchy_count_zero (N + 1) hx hx1 k
        rw [tsum_mul_left, tsum_geometric_of_lt_one hx hx1] at hl
        norm_num [x] at hl
        change H x ≤ 1 / 4 at ih
        linarith
      have hmon := exp_sub_monotone hR0 hH ih
      have he : Real.exp (1 / 4 + R) ≤ 17 / 13 := calc
        _ ≤ Real.exp (4 / 15) := Real.exp_le_exp_of_le (by linarith)
        _ ≤ _ := by
          convert Real.exp_le_two_add_div_two_sub (x := 4 / 15) (by norm_num) (by norm_num)
            using 1 <;> norm_num
      have hstep := hierarchy_partial_step (N := N + 1) (by omega) hx hx1
      change gradedPartial HierarchyClass (N + 1 + 1) x ≤ x + Real.exp (H x + R) - 1 - H x at hstep
      calc
        gradedPartial HierarchyClass (N + 1 + 1) x ≤
            x + (Real.exp (H x + R) - H x) - 1 := by linarith only [hstep]
        _ ≤ x + (Real.exp (1 / 4 + R) - 1 / 4) - 1 := by gcongr
        _ ≤ x + (17 / 13 - 1 / 4) - 1 := by gcongr
        _ ≤ _ := by norm_num [x]
  apply summable_of_sum_range_le (c := (1 / 4 : ℝ)) (weightTerm_nonneg _ hx)
  intro N
  cases N with
  | zero => simp
  | succ N => exact hbound N

/-- The total hierarchy series has a positive radius below one and converges
at that radius. The avoiding series converges there by coefficient domination. -/
theorem hierarchy_radius_convergence :
    0 < hierarchyRadius ∧ hierarchyRadius < 1 ∧
    Summable (fun n => (Nat.card (HierarchyClass n) : ℝ) * hierarchyRadius ^ n) ∧
    ∀ p : ℕ, Summable (fun n => (Nat.card (AvoidingHierarchy p n) : ℝ) * hierarchyRadius ^ n) := by
  obtain ⟨h₀, h₁, _, hs⟩ := boundary_convergence (by norm_num) total_small_convergence
  exact ⟨h₀, h₁, hs, fun p => avoiding_summable p h₀.le hs⟩

/-- The missing hierarchy at its own leaf grade makes the avoiding root
equation strictly subcritical at the total convergence radius. -/
theorem avoiding_hierarchy_noncritical {m : ℕ} (p : HierarchyClass m) :
    Real.exp (gradedSeries (AvoidingHierarchy p.val) hierarchyRadius +
      ∑' k, rootCycleTerm (gradedSeries (AvoidingHierarchy p.val)) hierarchyRadius k) < 2 := by
  obtain ⟨h₀, h₁, hs, _⟩ := hierarchy_radius_convergence
  have hA := avoiding_series_lt p h₀ hs
  have hR : cycleTail (AvoidingHierarchy p.val) hierarchyRadius ≤
      cycleTail HierarchyClass hierarchyRadius := by
    have hsH := (hierarchy_root_series h₀.le h₁ hs).1
    let fa := rootCycleTerm (gradedSeries (AvoidingHierarchy p.val)) hierarchyRadius
    let fh := rootCycleTerm (gradedSeries HierarchyClass) hierarchyRadius
    have hterm (k : ℕ) : fa k ≤ fh k := by
      change rootCycleTerm _ _ k ≤ rootCycleTerm _ _ k
      unfold rootCycleTerm
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hsk := summable_at_le HierarchyClass (pow_nonneg h₀.le _)
        (by simpa only [pow_one] using
          pow_le_pow_of_le_one h₀.le h₁.le (show 1 ≤ k + 2 by omega)) hs
      exact (avoiding_series_lt p (pow_pos h₀ _) hsk).le
    have hsa := hsH.of_nonneg_of_le (g := fa) (fun k =>
      div_nonneg (series_nonneg _ (pow_nonneg h₀.le _)) (by positivity)) hterm
    exact hsa.tsum_le_tsum hterm hsH
  exact (Real.exp_lt_exp.mpr (add_lt_add_of_lt_of_le hA hR)).trans_le
    (total_boundary_slope h₀ h₁ hs)

private theorem exp_step_lt {y C : ℝ} (h : Real.exp (y + C) < 2) :
    ∃ Y > y, Real.exp (Y + C) - Real.exp (y + C) < 2 * (Y - y) := by
  let E := Real.exp (y + C)
  have hE : 0 < E := Real.exp_pos _
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min zero_lt_one (div_pos (sub_pos.mpr h) hE))
  have hs : |t| ≤ 1 := by rw [abs_of_pos ht]; exact (ht'.trans_le (min_le_left _ _)).le
  have he := (le_abs_self (Real.exp t - 1 - t)).trans (Real.abs_exp_sub_one_sub_id_le hs)
  have htE : E * t < 2 - E := by
    have := (lt_div_iff₀ hE).mp (ht'.trans_le (min_le_right _ _))
    linarith
  refine ⟨y + t, by linarith, ?_⟩
  rw [show y + t + C = y + C + t by ring, Real.exp_add]
  change E * Real.exp t - E < 2 * (y + t - y)
  nlinarith [mul_nonneg hE.le (show 0 ≤ 1 + t + t ^ 2 - Real.exp t by linarith),
    mul_pos ht (show 0 < 2 - E - E * t by linarith)]

/-- Every fixed nonleaf exclusion gives convergence at a positive argument
strictly beyond the total radius. The finite count induction removes exactly
the forbidden root at each cutoff containing its children. -/
theorem avoiding_hierarchy_radius_gain {m : ℕ} (p : HierarchyClass m) (hm : 2 ≤ m) :
    ∃ r : ℝ, hierarchyRadius < r ∧ r < 1 ∧
      Summable (fun n => (Nat.card (AvoidingHierarchy p.val n) : ℝ) * r ^ n) := by
  let ρ := hierarchyRadius
  let F := AvoidingHierarchy p.val
  let A := gradedSeries F
  let R := cycleTail F
  obtain ⟨h₀, h₁, _, hsAll⟩ := hierarchy_radius_convergence
  have hsρ := hsAll p.val
  have hF0 : Nat.card (F 0) = 0 := Nat.eq_zero_of_le_zero
    ((avoiding_count_le p.val 0).trans_eq hierarchy_count_zero)
  obtain ⟨b, hb, hb'⟩ := exists_between (Real.lt_sqrt_self_iff.mpr ⟨h₀.ne', h₁⟩)
  have hb₀ : 0 < b := h₀.trans hb
  have hbρ : b ^ 2 < ρ := by
    change b ^ 2 < hierarchyRadius
    rw [← Real.sq_sqrt h₀.le]
    exact pow_lt_pow_left₀ hb' hb₀.le (by decide)
  have hb₁ : b < 1 := by by_contra! h; nlinarith
  obtain ⟨hcR, hsR⟩ := continuousOn_cycleTail F hF0 hb₀.le hb₁
    (summable_at_le F (sq_nonneg b) hbρ.le hsρ)
  obtain ⟨Y, hY, hstep⟩ := exp_step_lt (avoiding_hierarchy_noncritical p)
  have hY0 : 0 ≤ Y := (series_nonneg F h₀.le).trans hY.le
  let Ψ (x : ℝ) := x - x ^ m + Real.exp (Y + R x) - 1 - Y
  have hΨcont : ContinuousOn Ψ (Icc 0 b) := by
    have he : ContinuousOn (fun x => Real.exp (Y + R x)) (Icc 0 b) :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.add hcR)
    exact ((((continuous_id.sub (continuous_id.pow m)).continuousOn).add he).sub
      continuousOn_const).sub continuousOn_const
  have hΨ : Ψ ρ < Y := by
    have he := (avoiding_hierarchy_root_series p hm h₀.le h₁ hsρ).2
    change 2 * A ρ + 1 - ρ + ρ ^ m = Real.exp (A ρ + R ρ) at he
    change Real.exp (Y + R ρ) - Real.exp (A ρ + R ρ) < 2 * (Y - A ρ) at hstep
    dsimp [Ψ]
    linarith
  have hinit : gradedPartial F m ρ < Y := (partial_le_series F m h₀.le hsρ).trans_lt hY
  have hi : Icc 0 b ∈ 𝓝 ρ := mem_of_superset (Ioo_mem_nhds h₀ hb) Ioo_subset_Icc_self
  have hΨnear := ((hΨcont ρ ⟨h₀.le, hb.le⟩).continuousAt hi).eventually_lt
    continuousAt_const hΨ
  have hinitNear := (continuous_partial F m).continuousAt.eventually_lt continuousAt_const hinit
  have hrng : Ioo ρ b ∈ 𝓝[>] ρ := Ioo_mem_nhdsGT hb
  have hne : {r : ℝ | r ∈ Ioo ρ b ∧ Ψ r < Y ∧ gradedPartial F m r < Y}.Nonempty := by
    apply Filter.nonempty_of_mem (f := 𝓝[>] ρ)
    have hrng' : ∀ᶠ r in 𝓝[>] ρ, r ∈ Ioo ρ b := hrng
    filter_upwards [hrng', hΨnear.filter_mono nhdsWithin_le_nhds,
      hinitNear.filter_mono nhdsWithin_le_nhds] with r hr hψ hinit
    exact ⟨hr, hψ, hinit⟩
  obtain ⟨r, hr, hΨr, hinitr⟩ := hne
  have hr0 : 0 ≤ r := h₀.le.trans hr.1.le
  have hr1 := hr.2.trans hb₁
  have htail (N : ℕ) : (∑' k, rootCycleTerm (gradedPartial F N) r k) ≤ R r := by
    apply (partial_cycle_summable F hF0 N hr0 hr1).tsum_le_tsum _ (hsR r ⟨hr0, hr.2.le⟩)
    intro k
    have hpow := (pow_le_pow_left₀ hr0 hr.2.le (k + 2)).trans (pow_cycle_le_sq hb₀.le hb₁.le k)
    exact div_le_div_of_nonneg_right
      (partial_le_series F N (pow_nonneg hr0 _) (summable_at_le F (pow_nonneg hr0 _)
        (hpow.trans hbρ.le) hsρ)) (by positivity)
  have hpartial (N : ℕ) : gradedPartial F N r ≤ Y := by
    induction N with
    | zero => simpa [gradedPartial] using hY0
    | succ N ih =>
      by_cases hn : N + 1 ≤ m
      · exact (partial_mono_cutoff F hn hr0).trans hinitr.le
      · have hrec := avoiding_hierarchy_partial_step p hm (show m ≤ N by omega) hr0 hr1
        have he := Real.exp_le_exp_of_le (add_le_add_right (htail N) (gradedPartial F N r))
        have hm' := exp_sub_monotone (tail_nonneg F hr0) (partial_nonneg F N hr0) ih
        change gradedPartial F (N + 1) r ≤ r - r ^ m +
          Real.exp (gradedPartial F N r + ∑' k, rootCycleTerm (gradedPartial F N) r k) -
          1 - gradedPartial F N r at hrec
        change Real.exp (gradedPartial F N r + R r) - gradedPartial F N r ≤
          Real.exp (Y + R r) - Y at hm'
        dsimp [Ψ] at hΨr
        linarith only [hrec, he, hm', hΨr]
  exact ⟨r, hr.1, hr1, summable_of_sum_range_le (weightTerm_nonneg F hr0) hpartial⟩

private theorem exists_large_hierarchy_term {s : ℝ} (hs : hierarchyRadius < s) :
    ∃ k : ℕ, 0 < k ∧ 2 < weightTerm HierarchyClass s k := by
  have hρ := hierarchy_radius_convergence.1
  have hs₀ := hρ.trans hs
  by_contra! h
  obtain ⟨t, htρ, hts⟩ := exists_between hs
  have ht₀ := hρ.trans htρ
  have hratio := (div_lt_one hs₀).mpr hts
  have hgeom := (summable_geometric_of_lt_one (div_nonneg ht₀.le hs₀.le) hratio).mul_left 2
  have hsum : Summable (weightTerm HierarchyClass t) := by
    refine hgeom.of_nonneg_of_le (weightTerm_nonneg _ ht₀.le) fun n => ?_
    have hbound : weightTerm HierarchyClass s n ≤ 2 := by
      cases n with
      | zero => norm_num [weightTerm, hierarchy_count_zero]
      | succ n => exact h _ (Nat.succ_pos n)
    calc
      weightTerm HierarchyClass t n =
          weightTerm HierarchyClass s n * (t / s) ^ n := by
        rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hs₀.ne']
      _ ≤ 2 * (t / s) ^ n :=
        mul_le_mul_of_nonneg_right hbound (pow_nonneg (div_nonneg ht₀.le hs₀.le) _)
  exact htρ.not_ge (le_csSup convergence_bdd ⟨ht₀.le, hsum⟩)

/-- At each argument strictly between the total radius and one, the total
hierarchy counts have a uniform exponential lower bound at every positive grade. -/
theorem hierarchy_exponential_lower_bound {s : ℝ} (hs : hierarchyRadius < s) (hs₁ : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → C / s ^ n ≤ (Nat.card (HierarchyClass n) : ℝ) := by
  have hs₀ := hierarchy_radius_convergence.1.trans hs
  obtain ⟨k, hk₀, hk⟩ := exists_large_hierarchy_term hs
  let H := weightTerm HierarchyClass s
  have hmul (j l : ℕ) : H j * H l ≤ 2 * H (j + l) := by
    have hcount : (Nat.card (HierarchyClass j) : ℝ) * Nat.card (HierarchyClass l) ≤
        2 * Nat.card (HierarchyClass (j + l)) := by
      exact_mod_cast hierarchy_binary_count j l
    calc
      H j * H l = ((Nat.card (HierarchyClass j) : ℝ) * Nat.card (HierarchyClass l)) *
          s ^ (j + l) := by
        dsimp [H]
        rw [pow_add]
        ring
      _ ≤ 2 * H (j + l) := by
        simpa only [H, mul_assoc] using
          mul_le_mul_of_nonneg_right hcount (pow_nonneg hs₀.le (j + l))
  -- The large term propagates the lower bound from each of the first k grades.
  have hlower (n : ℕ) : 0 < n → s ^ k ≤ H n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hnk : n ≤ k
      · have hone : 1 ≤ (Nat.card (HierarchyClass n) : ℝ) := by
          exact_mod_cast hierarchy_count_pos hn
        exact (pow_le_pow_of_le_one hs₀.le hs₁.le hnk).trans (by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hone (pow_nonneg hs₀.le n))
      · have hprev := ih (n - k) (by omega) (by omega)
        have hstep := hmul (n - k) k
        rw [Nat.sub_add_cancel (by omega : k ≤ n)] at hstep
        have hscale : H (n - k) * 2 ≤ H (n - k) * H k :=
          mul_le_mul_of_nonneg_left hk.le (weightTerm_nonneg HierarchyClass hs₀.le (n - k))
        have hnext : H (n - k) * 2 ≤ H n * 2 := calc
          _ ≤ 2 * H n := hscale.trans hstep
          _ = _ := mul_comm _ _
        exact hprev.trans (le_of_mul_le_mul_right hnext (by norm_num))
  exact ⟨s ^ k, pow_pos hs₀ _, fun n hn => (div_le_iff₀ (pow_pos hs₀ _)).mpr (hlower n hn)⟩

/-- The proportion of hierarchies avoiding any fixed nonleaf pattern tends to zero. -/
theorem avoiding_hierarchy_ratio_tendsto_zero {m : ℕ} (p : HierarchyClass m) (hm : 2 ≤ m) :
    Tendsto (fun n : ℕ => (Nat.card (AvoidingHierarchy p.val n) : ℝ) /
      Nat.card (HierarchyClass n)) atTop (𝓝 0) := by
  obtain ⟨r, hr, hr₁, hrSum⟩ := avoiding_hierarchy_radius_gain p hm
  obtain ⟨s, hs, hsr⟩ := exists_between hr
  have hs₀ := hierarchy_radius_convergence.1.trans hs
  obtain ⟨C, hC, hbound⟩ := hierarchy_exponential_lower_bound hs (hsr.trans hr₁)
  have hsum := summable_at_le (AvoidingHierarchy p.val) hs₀.le hsr.le hrSum
  have hlimit : Tendsto (fun n => weightTerm (AvoidingHierarchy p.val) s n / C) atTop (𝓝 0) := by
    simpa only [zero_div] using hsum.tendsto_atTop_zero.div_const C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimit
    (Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
  refine (eventually_gt_atTop 0).mono fun n hn => ?_
  have hpos : 0 < (Nat.card (HierarchyClass n) : ℝ) := by
    exact_mod_cast hierarchy_count_pos hn
  apply (div_le_div_iff₀ hpos hC).mpr
  have hscaled := mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (pow_pos hs₀ n)).mp (hbound n hn))
    (Nat.cast_nonneg (α := ℝ) (Nat.card (AvoidingHierarchy p.val n)))
  convert hscaled using 1
  dsimp [weightTerm]
  ring

/-- The same seven-leaf pattern bounds the fraction of singleton Laplacian
fibers in each unlabeled population at every order at least two. Both fractions
tend to zero. -/
theorem seven_leaf_singleton_proportions_tendsto_zero :
    ∃ p : HierarchyClass 7,
      (∀ n : ℕ, 2 ≤ n →
        (Nat.card (SingletonLapFiber (@classConnected n)) : ℝ) /
            Nat.card (ConnectedCographClass n) ≤
          (Nat.card (AvoidingHierarchy p.val n) : ℝ) / Nat.card (HierarchyClass n) ∧
        (Nat.card (SingletonLapFiber (n := n) (fun _ => True)) : ℝ) /
            Nat.card (CographClass n) ≤
          (Nat.card (AvoidingHierarchy p.val n) : ℝ) / Nat.card (HierarchyClass n)) ∧
      Tendsto (fun n : ℕ => (Nat.card (SingletonLapFiber (@classConnected n)) : ℝ) /
        Nat.card (ConnectedCographClass n)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (Nat.card (SingletonLapFiber (n := n) (fun _ => True)) : ℝ) /
        Nat.card (CographClass n)) atTop (𝓝 0) := by
  obtain ⟨p, hbounds⟩ := seven_leaf_singleton_bounds
  have hfinite (n : ℕ) (hn : 2 ≤ n) := by
    exact And.intro
      (show (Nat.card (SingletonLapFiber (@classConnected n)) : ℝ) /
          Nat.card (ConnectedCographClass n) ≤
        (Nat.card (AvoidingHierarchy p.val n) : ℝ) / Nat.card (HierarchyClass n) by
        rw [(cograph_population_counts hn).1]
        exact div_le_div_of_nonneg_right (by exact_mod_cast (hbounds n hn).1)
          (Nat.cast_nonneg _))
      (show (Nat.card (SingletonLapFiber (n := n) (fun _ => True)) : ℝ) /
          Nat.card (CographClass n) ≤
        (Nat.card (AvoidingHierarchy p.val n) : ℝ) / Nat.card (HierarchyClass n) by
        rw [(cograph_population_counts hn).2, Nat.cast_mul, Nat.cast_ofNat]
        calc
          _ ≤ (2 * (Nat.card (AvoidingHierarchy p.val n) : ℝ)) /
              (2 * (Nat.card (HierarchyClass n) : ℝ)) :=
            div_le_div_of_nonneg_right (by exact_mod_cast (hbounds n hn).2) (by positivity)
          _ = _ := mul_div_mul_left _ _ (by norm_num))
  have hlimit := avoiding_hierarchy_ratio_tendsto_zero p (by decide)
  have hlarge : ∀ᶠ n : ℕ in atTop, 2 ≤ n := eventually_ge_atTop 2
  refine ⟨p, hfinite, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimit
      (Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (hlarge.mono fun n hn => (hfinite n hn).1)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimit
      (Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (hlarge.mono fun n hn => (hfinite n hn).2)

#print axioms hierarchy_radius_convergence
#print axioms avoiding_hierarchy_noncritical
#print axioms avoiding_hierarchy_radius_gain
#print axioms hierarchy_exponential_lower_bound
#print axioms avoiding_hierarchy_ratio_tendsto_zero
#print axioms seven_leaf_singleton_proportions_tendsto_zero

end

end D5.S3.Combinatorics.SpectralGraph.NormalizedCographCotree
