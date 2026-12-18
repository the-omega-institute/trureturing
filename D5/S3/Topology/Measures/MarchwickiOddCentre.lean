/- GID: D5/S3/Topology/Measures/MarchwickiOddCentre
   generality: I
   mirror-B: D5/B/S3/Topology/Measures/MarchwickiOddCentre
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Topology/Measures/MarchwickiOddCentre.claim; result=D5/S3/Topology/Measures/MarchwickiOddCentre.result; claim=D5/S3/Topology/Measures/MarchwickiOddCentre.claim
   digest: Odd Minkowski powers can have central interior while the next power has gaps at its centre. -/

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Data.Set.BoolIndicator
import Mathlib.Tactic

/-!
# Marchwicki's Question 4.8

Section 1 of Marchwicki's arXiv:2612.25562v1 identifies central Cantor sets
with normalized fast-convergent achievement sets. This module treats the
implication in the first clause of Question 4.8.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter
open scoped Pointwise Topology

namespace D5.S3.Topology.Measures.MarchwickiOddCentre

noncomputable section

private def tail (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑' j : ℕ, a (n + 1 + j)

private def achievement (a : ℕ → ℝ) : Set ℝ :=
  {y | ∃ A : Set ℕ, HasSum (fun i : A => a i.val) y}

private def minkowski (m : ℕ) (C : Set ℝ) : Set ℝ :=
  {y | ∃ f : Fin m → ℝ, (∀ i, f i ∈ C) ∧ ∑ i, f i = y}

/-- The first implication of Question 4.8, using the normalized series
characterization of central Cantor sets. -/
def claim : Prop :=
  ∀ p : ℕ, 5 ≤ p → Odd p →
    ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Summable a → (∑' n, a n) = 1 →
      (∀ n, tail a n < a n) →
      let C := achievement a
      (p : ℝ) / 2 ∈ interior (minkowski p C) →
        ((p : ℝ) + 1) / 2 ∈ interior (minkowski (p + 1) C)


private def countTerm (a : ℕ → ℝ) {m : ℕ} (c : ℕ → Fin (m + 1)) (n : ℕ) : ℝ :=
  (c n : ℕ) * a n

private lemma countTerm_summable {a : ℕ → ℝ} (ha : Summable a) (hp : ∀ n, 0 ≤ a n)
    {m : ℕ} (c : ℕ → Fin (m + 1)) : Summable (countTerm a c) := by
  apply (ha.mul_left (m : ℝ)).of_nonneg_of_le
  · intro n
    exact mul_nonneg (Nat.cast_nonneg _) (hp n)
  · intro n
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ (c n).isLt) (hp n)

private lemma mem_achievement_iff {a : ℕ → ℝ} {y : ℝ} :
    y ∈ achievement a ↔ ∃ c : ℕ → Fin 2, HasSum (countTerm a c) y := by
  classical
  change (∃ A : Set ℕ, HasSum (fun i : A => a i.val) y) ↔ _
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨fun n => if n ∈ A then 1 else 0, ?_⟩
    have he : countTerm a (fun n => if n ∈ A then (1 : Fin 2) else 0) = A.indicator a := by
      funext n
      by_cases hn : n ∈ A <;> simp [countTerm, Set.indicator, hn]
    rw [he]
    exact hasSum_subtype_iff_indicator.mp hA
  · rintro ⟨c, hc⟩
    let A : Set ℕ := {n | c n = 1}
    refine ⟨A, hasSum_subtype_iff_indicator.mpr ?_⟩
    convert hc using 1
    funext n
    have h : c n = 0 ∨ c n = 1 := by have := (c n).isLt; omega
    rcases h with h | h <;> simp [A, countTerm, Set.indicator, h]

private def countBits {m : ℕ} (c : Fin m → Fin 2) : Fin (m + 1) :=
  ⟨∑ i, (c i : ℕ), Nat.lt_succ_of_le (calc
    ∑ i, (c i : ℕ) ≤ ∑ _ : Fin m, 1 := Finset.sum_le_sum fun i _ => by have := (c i).isLt; omega
    _ = m := by simp)⟩

private lemma countBits_initial {m : ℕ} (r : Fin (m + 1)) :
    countBits (fun i : Fin m => if i.val < r.val then (1 : Fin 2) else 0) = r := by
  apply Fin.ext
  change (∑ i : Fin m, ((if i.val < r.val then (1 : Fin 2) else 0) : Fin 2).val) = r.val
  simp only [apply_ite Fin.val, Fin.val_one, Fin.val_zero, Finset.sum_boole]
  have hsub : (Finset.univ.filter fun i : Fin m => i.val < r.val) =
      Finset.univ.map (Fin.castLEEmb (Nat.le_of_lt_succ r.isLt)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi => ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
  rw [hsub]
  simp

private lemma countBits_sum {a : ℕ → ℝ} (ha : Summable a) (hp : ∀ n, 0 ≤ a n)
    {m : ℕ} (c : Fin m → ℕ → Fin 2) :
    (∑ i, ∑' n, countTerm a (c i) n) = ∑' n, countTerm a (fun n => countBits (c · n)) n := by
  rw [← Summable.tsum_finsetSum (fun i _ => countTerm_summable ha hp (c i))]
  apply tsum_congr
  intro n
  simp [countTerm, countBits, Nat.cast_sum, Finset.sum_mul]

private lemma mem_minkowski_iff {a : ℕ → ℝ} (ha : Summable a) (hp : ∀ n, 0 ≤ a n)
    {m : ℕ} {y : ℝ} :
    y ∈ minkowski m (achievement a) ↔ ∃ c : ℕ → Fin (m + 1), HasSum (countTerm a c) y := by
  classical
  constructor
  · rintro ⟨f, hf, rfl⟩
    choose c hc using fun i => mem_achievement_iff.mp (hf i)
    refine ⟨fun n => countBits (c · n), (countTerm_summable ha hp _).hasSum_iff.mpr ?_⟩
    rw [← countBits_sum ha hp]
    simp_rw [(hc _).tsum_eq]
  · rintro ⟨c, hc⟩
    let d (i : Fin m) (n : ℕ) : Fin 2 := if i.val < (c n).val then 1 else 0
    refine ⟨fun i => ∑' n, countTerm a (d i) n,
      fun i => mem_achievement_iff.mpr ⟨d i, (countTerm_summable ha hp _).hasSum⟩, ?_⟩
    rw [countBits_sum ha hp, show (fun n => countBits (d · n)) = c from
      funext fun n => countBits_initial (c n), hc.tsum_eq]

private def consTerm (h : ℝ) (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => h
  | n + 1 => a n

private lemma consTerm_hasSum {h v : ℝ} {a : ℕ → ℝ} (ha : HasSum a v) :
    HasSum (consTerm h a) (h + v) := by
  have hs : Summable (consTerm h a) := (summable_nat_add_iff 1).mp (by simpa [consTerm] using ha.summable)
  apply hs.hasSum_iff.mpr
  rw [hs.tsum_eq_zero_add]
  simpa [consTerm] using ha.tsum_eq

private lemma minkowski_cons {a : ℕ → ℝ} (ha : Summable a) (hp : ∀ n, 0 ≤ a n)
    {h : ℝ} (hh : 0 ≤ h) (m : ℕ) {y : ℝ} :
    y ∈ minkowski m (achievement (consTerm h a)) ↔
      ∃ j : Fin (m + 1), ∃ z ∈ minkowski m (achievement a), (j.val : ℝ) * h + z = y := by
  have hsum := (consTerm_hasSum (h := h) ha.hasSum).summable
  have hpos (n : ℕ) : 0 ≤ consTerm h a n := by
    cases n with
    | zero => exact hh
    | succ n => exact hp n
  rw [mem_minkowski_iff hsum hpos]
  constructor
  · rintro ⟨c, hc⟩
    let d (n : ℕ) := c (n + 1)
    have hd := (countTerm_summable ha hp d).hasSum
    have he : countTerm (consTerm h a) c = consTerm ((c 0).val * h) (countTerm a d) := by
      funext n
      cases n <;> rfl
    refine ⟨c 0, _, (mem_minkowski_iff ha hp).mpr ⟨d, hd⟩, ?_⟩
    exact (he ▸ hc).unique (consTerm_hasSum hd) |>.symm
  · rintro ⟨j, z, hz, rfl⟩
    obtain ⟨d, hd⟩ := (mem_minkowski_iff ha hp).mp hz
    let c : ℕ → Fin (m + 1) | 0 => j | n + 1 => d n
    refine ⟨c, ?_⟩
    convert consTerm_hasSum (h := (j.val : ℝ) * h) hd using 1
    funext n
    cases n <;> rfl


section DigitSeries

variable {α : Type} {q M : ℝ}

private def digitTerm (q : ℝ) (digit : α → ℤ) (w : ℕ → α) (n : ℕ) : ℝ :=
  (digit (w n) : ℝ) * q ^ n

private def expansion (q : ℝ) (digit : α → ℤ) (w : ℕ → α) : ℝ :=
  ∑' n, digitTerm q digit w n

private def digitSet (q : ℝ) (digit : α → ℤ) : Set ℝ := range (expansion q digit)

private lemma digitTerm_bound {digit : α → ℤ} (hq : 0 ≤ q)
    (hd : ∀ d, |(digit d : ℝ)| ≤ M) (w : ℕ → α) (n : ℕ) :
    ‖digitTerm q digit w n‖ ≤ M * q ^ n := by
  rw [digitTerm, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq _)]
  exact mul_le_mul_of_nonneg_right (hd _) (pow_nonneg hq _)

private lemma digitTerm_summable {digit : α → ℤ} (hq : 0 ≤ q) (hq' : q < 1)
    (hd : ∀ d, |(digit d : ℝ)| ≤ M) (w : ℕ → α) : Summable (digitTerm q digit w) :=
  ((summable_geometric_of_lt_one hq hq').mul_left M).of_norm_bounded (digitTerm_bound hq hd w)

private lemma digitSet_compact [Finite α] [TopologicalSpace α] [DiscreteTopology α]
    {digit : α → ℤ} (hq : 0 ≤ q) (hq' : q < 1) (hd : ∀ d, |(digit d : ℝ)| ≤ M) :
    IsCompact (digitSet q digit) := by
  apply isCompact_range
  refine continuous_tsum (fun n => ?_) ((summable_geometric_of_lt_one hq hq').mul_left M)
    (fun n w => digitTerm_bound hq hd w n)
  exact ((continuous_of_discreteTopology (f := fun d : α => (digit d : ℝ))).comp
    (continuous_apply n)).mul continuous_const

private lemma expansion_bound {digit : α → ℤ} (hq : 0 ≤ q) (hq' : q < 1)
    (hd : ∀ d, |(digit d : ℝ)| ≤ M) (w : ℕ → α) :
    |expansion q digit w| ≤ M / (1 - q) := by
  have hgeo := (hasSum_geometric_of_lt_one hq hq').mul_left M
  have hnorm := hgeo.summable.of_nonneg_of_le (fun _ => norm_nonneg _) (digitTerm_bound hq hd w)
  rw [← Real.norm_eq_abs, expansion, div_eq_mul_inv, ← hgeo.tsum_eq]
  exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum (digitTerm_bound hq hd w) hgeo.summable)

private lemma expansion_head {digit : α → ℤ} (hq : 0 ≤ q) (hq' : q < 1)
    (hd : ∀ d, |(digit d : ℝ)| ≤ M) (w : ℕ → α) :
    expansion q digit w = (digit (w 0) : ℝ) + q * expansion q digit (fun n => w (n + 1)) := by
  rw [expansion, (digitTerm_summable hq hq' hd w).tsum_eq_zero_add]
  simp only [digitTerm, pow_zero, mul_one, expansion, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  rw [pow_succ]
  ring

private def prepend (d : α) (w : ℕ → α) : ℕ → α
  | 0 => d
  | n + 1 => w n

private lemma prepend_mem {digit : α → ℤ} (hq : 0 ≤ q) (hq' : q < 1)
    (hd : ∀ d, |(digit d : ℝ)| ≤ M) (d : α) {x : ℝ} (hx : x ∈ digitSet q digit) :
    (digit d : ℝ) + q * x ∈ digitSet q digit := by
  obtain ⟨w, rfl⟩ := hx
  exact ⟨prepend d w, expansion_head hq hq' hd _⟩

private lemma floor_grid_tendsto {N : ℤ} (hN : 1 < (N : ℝ)) (x : ℝ) :
    Tendsto (fun n : ℕ => (⌊(N : ℝ) ^ n * x⌋ : ℝ) / (N : ℝ) ^ n) atTop (𝓝 x) := by
  have hq : 0 < 1 / (N : ℝ) := by positivity
  have hq' : 1 / (N : ℝ) < 1 := (div_lt_one (by positivity)).2 hN
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq'
  have hl : Tendsto (fun n : ℕ => x - (1 / (N : ℝ)) ^ n) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.sub hp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
  · intro n
    have hpow : 0 < (N : ℝ) ^ n := by positivity
    apply (le_div_iff₀ hpow).2
    change (x - (1 / (N : ℝ)) ^ n) * (N : ℝ) ^ n ≤ (⌊(N : ℝ) ^ n * x⌋ : ℝ)
    rw [div_pow, one_pow, sub_mul, div_mul_cancel₀ _ hpow.ne']
    linarith only [Int.lt_floor_add_one ((N : ℝ) ^ n * x)]
  · intro n
    exact (div_le_iff₀ (by positivity)).2
      (by simpa [mul_comm] using Int.floor_le ((N : ℝ) ^ n * x))

private lemma residue_interior [Finite α] {N : ℤ} (hN : 1 < (N : ℝ))
    {digit : α → ℤ} (hd : ∀ d, |(digit d : ℝ)| ≤ M) (d0 : α) (h0 : digit d0 = 0)
    (hres : ∀ z : ℤ, ∃ d k, z = digit d + N * k) :
    (interior (digitSet (1 / (N : ℝ)) digit)).Nonempty := by
  let : TopologicalSpace α := ⊥
  let : DiscreteTopology α := ⟨rfl⟩
  let q : ℝ := 1 / (N : ℝ)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq' : q < 1 := (div_lt_one (by positivity)).2 hN
  let K := digitSet q digit
  let A := q • K
  let T := A + range ((↑) : ℤ → ℝ)
  have hA : IsCompact A := (digitSet_compact hq.le hq' hd).smul q
  have hzero : (0 : ℝ) ∈ K := ⟨fun _ => d0, by simp [expansion, digitTerm, h0]⟩
  have hint (z : ℤ) : (z : ℝ) ∈ T :=
    ⟨0, mem_smul_set.mpr ⟨0, hzero, smul_zero _⟩, z, mem_range_self z, zero_add _⟩
  have hscale {x : ℝ} (hx : x ∈ T) : q * x ∈ T := by
    obtain ⟨a, ha, _, ⟨z, rfl⟩, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := mem_smul_set.mp ha
    obtain ⟨d, k, hk⟩ := hres z
    refine ⟨q * ((digit d : ℝ) + q * y),
      mem_smul_set.mpr ⟨_, prepend_mem hq.le hq' hd d hy, rfl⟩, k, mem_range_self k, ?_⟩
    have hk' : (z : ℝ) = (digit d : ℝ) + (N : ℝ) * (k : ℝ) := by exact_mod_cast hk
    change _ = q * (q * y + (z : ℝ))
    rw [hk']
    dsimp [q]
    field_simp
    ring
  have hgrid (z : ℤ) (n : ℕ) : (z : ℝ) / (N : ℝ) ^ n ∈ T := by
    induction n with
    | zero => simpa using hint z
    | succ n ih =>
      convert hscale ih using 1
      rw [pow_succ, div_mul_eq_div_div]
      dsimp [q]
      ring
  have hclosed : IsClosed T := Real.isClosed_range_intCast.add_left_of_isCompact hA
  have hT (x : ℝ) : x ∈ T := hclosed.mem_of_tendsto (floor_grid_tendsto hN x)
    (Eventually.of_forall fun n => hgrid ⌊(N : ℝ) ^ n * x⌋ n)
  let translate (z : ℤ) := (Homeomorph.subRight (z : ℝ)) ⁻¹' A
  have hclosed' (z : ℤ) : IsClosed (translate z) :=
    hA.isClosed.preimage (Homeomorph.subRight (z : ℝ)).continuous
  have hcover : (⋃ z, translate z) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨a, ha, _, ⟨z, rfl⟩, rfl⟩ := hT x
    exact mem_iUnion.mpr ⟨z, by simpa [translate] using ha⟩
  obtain ⟨z, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hclosed' hcover
  change x ∈ interior ((Homeomorph.subRight (z : ℝ)) ⁻¹' A) at hx
  rw [← Homeomorph.preimage_interior] at hx
  have hnonempty : (interior A).Nonempty := ⟨x - (z : ℝ), hx⟩
  change (interior (q • K)).Nonempty at hnonempty
  rw [interior_smul₀ hq.ne'] at hnonempty
  obtain ⟨_, ⟨y, hy, _⟩⟩ := hnonempty
  exact ⟨y, hy⟩

end DigitSeries


section Blocks

private def blockTerm (q : ℝ) (k : Fin 3 → ℝ) (n : ℕ) : ℝ :=
  k ((Nat.divModEquiv 3 n).2) * q ^ (Nat.divModEquiv 3 n).1

private lemma blockTerm_at (q : ℝ) (k : Fin 3 → ℝ) (n : ℕ) (i : Fin 3) :
    blockTerm q k (3 * n + i.val) = k i * q ^ n := by
  have he : 3 * n + i.val = (Nat.divModEquiv 3).symm (n, i) := by
    simp [Nat.divModEquiv, Nat.mul_comm]
  unfold blockTerm
  rw [he, Equiv.apply_symm_apply]

private lemma block_group {f : ℕ → ℝ} (hf : Summable f) :
    (∑' n, f n) = ∑' n : ℕ, ∑ i : Fin 3, f (3 * n + i.val) := by
  let e := (Nat.divModEquiv 3).symm
  have hs : Summable (f ∘ e) := e.summable_iff.mpr hf
  rw [← e.tsum_eq f]
  change (∑' n, (f ∘ e) n) = _
  rw [hs.tsum_prod]
  simp [e, Nat.divModEquiv, tsum_fintype, Nat.mul_comm]

private lemma blockTerm_hasSum {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (k : Fin 3 → ℝ) :
    HasSum (blockTerm q k) ((∑ i, k i) / (1 - q)) := by
  have hg := hasSum_geometric_of_lt_one hq hq'
  have hs : Summable (blockTerm q k) := by
    change Summable ((fun x : ℕ × Fin 3 => k x.2 * q ^ x.1) ∘ Nat.divModEquiv 3)
    apply (Nat.divModEquiv 3).summable_iff.mpr
    have hk : Summable (fun i => ‖k i‖) := Summable.of_finite
    have hnorm : Summable (fun n => ‖q ^ n‖) := by
      convert hg.summable using 1
      funext n
      exact Real.norm_of_nonneg (pow_nonneg hq n)
    exact (Equiv.prodComm (Fin 3) ℕ).symm.summable_iff.mpr
      (summable_mul_of_summable_norm hk hnorm)

  apply hs.hasSum_iff.mpr
  rw [block_group hs]
  simp_rw [blockTerm_at, ← Finset.sum_mul]
  simpa [div_eq_mul_inv] using (hg.mul_left (∑ i, k i)).tsum_eq

private lemma tail_step {a : ℕ → ℝ} (ha : Summable a) (n : ℕ) :
    tail a n = a (n + 1) + tail a (n + 1) := by
  have hs : Summable (fun j : ℕ => a (n + 1 + j)) := by
    simpa only [Nat.add_comm (n + 1)] using (summable_nat_add_iff (n + 1)).mpr ha
  unfold tail
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.add_zero]
  congr 1
  apply tsum_congr
  intro j
  congr 1
  omega

private lemma blockTail_last {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (k : Fin 3 → ℝ) (n : ℕ) :
    tail (blockTerm q k) (3 * n + 2) = q ^ (n + 1) * ((∑ i, k i) / (1 - q)) := by
  have shift (j : ℕ) : blockTerm q k (3 * n + 2 + 1 + j) =
      q ^ (n + 1) * blockTerm q k j := by
    obtain ⟨⟨l, i⟩, rfl⟩ := (Nat.divModEquiv 3).symm.surjective j
    change blockTerm q k (3 * n + 2 + 1 + (l * 3 + i.val)) =
      q ^ (n + 1) * blockTerm q k (l * 3 + i.val)
    rw [show 3 * n + 2 + 1 + (l * 3 + i.val) = 3 * (n + 1 + l) + i.val by omega,
      show l * 3 + i.val = 3 * l + i.val by omega, blockTerm_at, blockTerm_at, pow_add]
    ring
  unfold tail
  simp_rw [shift, tsum_mul_left, (blockTerm_hasSum hq hq' k).tsum_eq]

private def blockDigit (k : Fin 3 → ℤ) {m : ℕ} (d : Fin 3 → Fin (m + 1)) : ℤ :=
  ∑ i, (d i).val * k i

private lemma block_minkowski {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) {c : ℝ} (hc : 0 ≤ c)
    (k : Fin 3 → ℤ) (hk : ∀ i, 0 ≤ k i) (m : ℕ) {y : ℝ} :
    y ∈ minkowski m (achievement (blockTerm q fun i => c * (k i : ℝ))) ↔
      ∃ w : ℕ → Fin 3 → Fin (m + 1), c * expansion q (blockDigit k) w = y := by
  let a := blockTerm q fun i => c * (k i : ℝ)
  have ha := (blockTerm_hasSum hq hq' (fun i => c * (k i : ℝ))).summable
  have hp (j : ℕ) : 0 ≤ a j :=
    mul_nonneg (mul_nonneg hc (by exact_mod_cast hk _)) (pow_nonneg hq _)
  have he (d : ℕ → Fin (m + 1)) :
      (∑' n, countTerm a d n) =
        c * expansion q (blockDigit k) (fun n i => d (3 * n + i.val)) := by
    rw [block_group (countTerm_summable ha hp d), expansion, ← tsum_mul_left]
    apply tsum_congr
    intro n
    simp only [countTerm, blockTerm_at, digitTerm, blockDigit, Int.cast_sum, Int.cast_mul,
      Int.cast_natCast, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  change y ∈ minkowski m (achievement a) ↔ _
  rw [mem_minkowski_iff ha hp]
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨_, (he d).symm.trans hd.tsum_eq⟩
  · rintro ⟨w, hw⟩
    let d (n : ℕ) := w (Nat.divModEquiv 3 n).1 (Nat.divModEquiv 3 n).2
    refine ⟨d, (countTerm_summable ha hp d).hasSum_iff.mpr ?_⟩
    have hd (n : ℕ) (i : Fin 3) : d (3 * n + i.val) = w n i := by
      have he : 3 * n + i.val = (Nat.divModEquiv 3).symm (n, i) := by
        simp [Nat.divModEquiv, Nat.mul_comm]
      dsimp only [d]
      rw [he, Equiv.apply_symm_apply]
    rw [he]
    simp_rw [hd]
    exact hw

end Blocks


section Weights

private def weights (b : ℕ) : Fin 3 → ℤ :=
  ![(b : ℤ)^2 * ((b : ℤ) - 1), (b : ℤ) * ((b : ℤ) - 1), (b : ℤ) + 1]

private lemma weights_pos {b : ℕ} (hb : 6 ≤ b) (i : Fin 3) : 0 < weights b i := by
  have hb' : 6 ≤ (b : ℤ) := by exact_mod_cast hb
  have h1 : 0 < (b : ℤ) - 1 := by omega
  fin_cases i <;> simp [weights] <;> positivity

private lemma weights_sum (b : ℕ) : ∑ i, (weights b i : ℝ) = (b : ℝ)^3 + 1 := by
  simp [Fin.sum_univ_three, weights]
  ring

private lemma blockDigit_expr {b m : ℕ} (d : Fin 3 → Fin (m + 1)) :
    (blockDigit (weights b) d : ℝ) =
      (d 0).val * (b : ℝ)^2 * ((b : ℝ) - 1) +
      (d 1).val * (b : ℝ) * ((b : ℝ) - 1) + (d 2).val * ((b : ℝ) + 1) := by
  simp [blockDigit, Fin.sum_univ_three, weights]
  ring

private lemma blockDigit_bounds {b : ℕ} (hb : 6 ≤ b) {m : ℕ} (d : Fin 3 → Fin (m + 1)) :
    0 ≤ (blockDigit (weights b) d : ℝ) ∧
      (blockDigit (weights b) d : ℝ) ≤ (m : ℝ) * ((b : ℝ)^3 + 1) := by
  simp only [blockDigit, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ← weights_sum b, Finset.mul_sum]
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _)
      (by exact_mod_cast (weights_pos hb i).le)
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_of_lt_succ (d i).isLt) (by exact_mod_cast (weights_pos hb i).le)

private lemma fin_of_remainder {b : ℕ} (hb : 0 < b) (z : ℤ) :
    ∃ i : Fin b, (i.val : ℤ) = z % (b : ℤ) := by
  have hB : 0 < (b : ℤ) := by exact_mod_cast hb
  have he := Int.toNat_of_nonneg (Int.emod_nonneg z hB.ne')
  have hlt := Int.emod_lt_of_pos z hB
  rw [← he] at hlt
  exact ⟨⟨_, by exact_mod_cast hlt⟩, he⟩

/-- Select the three coefficients in increasing order of radix significance. -/
private lemma weights_residue {p : ℕ} (z : ℤ) :
    ∃ (d : Fin 3 → Fin (p + 1)) (j : ℤ),
      z = blockDigit (weights (p + 1)) d + ((p + 1 : ℕ) : ℤ)^3 * j := by
  let B : ℤ := (p + 1 : ℕ)
  let t := z / B - z % B
  let v := -((-t) / B) - (-t) % B
  let j := -((-v) / B) - (-v) % B
  obtain ⟨c, hc⟩ := fin_of_remainder (Nat.succ_pos p) z
  obtain ⟨d, hd⟩ := fin_of_remainder (Nat.succ_pos p) (-t)
  obtain ⟨e, he⟩ := fin_of_remainder (Nat.succ_pos p) (-v)
  change (c.val : ℤ) = z % B at hc
  change (d.val : ℤ) = (-t) % B at hd
  change (e.val : ℤ) = (-v) % B at he
  have hz : z = (B + 1) * (c.val : ℤ) + B * t := by
    rw [hc]
    dsimp [t]
    linear_combination -(Int.emod_add_mul_ediv z B)
  have ht : t = (B - 1) * (d.val : ℤ) + B * v := by
    rw [hd]
    dsimp [v]
    linear_combination Int.emod_add_mul_ediv (-t) B
  have hv : v = (B - 1) * (e.val : ℤ) + B * j := by
    rw [he]
    dsimp [j]
    linear_combination Int.emod_add_mul_ediv (-v) B
  refine ⟨![e, d, c], j, ?_⟩
  change z = blockDigit (weights (p + 1)) ![e, d, c] + B^3 * j
  simp only [blockDigit, Fin.sum_univ_three, weights, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  change z = (e.val : ℤ) * (B^2 * (B - 1)) + (d.val : ℤ) * (B * (B - 1)) +
    (c.val : ℤ) * (B + 1) + B^3 * j
  linear_combination hz + B * ht + B^2 * hv

private lemma weights_inequalities {B : ℝ} (hb : 6 ≤ B) :
    1 < B^3 ∧
    B * (B^3 + 1) / (B^3 - 1) < B + 1 ∧
    B + 1 ≤ B^2 * (B - 1) - (B / 2) * (B * (B - 1) + (B + 1)) ∧
    B + 1 ≤ B * (B - 1) - (B / 2) * (B + 1) := by
  have hsq : 36 ≤ B^2 := by nlinarith
  have hcube : 36 * B ≤ B^3 := by nlinarith [mul_nonneg (show 0 ≤ B by linarith) (sub_nonneg.mpr hsq)]
  have hN : 1 < B^3 := by linarith
  refine ⟨hN, (div_lt_iff₀ (sub_pos.mpr hN)).2 ?_, ?_, ?_⟩
  · nlinarith only [hcube, hb]
  · nlinarith only [hcube, hsq, hb]
  · nlinarith only [hsq, hb, mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ B - 5 by linarith)]

end Weights

end
end D5.S3.Topology.Measures.MarchwickiOddCentre
