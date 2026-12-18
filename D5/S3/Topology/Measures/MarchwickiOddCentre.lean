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


section CentreGap

private lemma digitSet_gap {α : Type} {q M δ : ℝ} {digit : α → ℤ}
    (hq : 0 < q) (hq' : q < 1) (hM : 0 < M) (hd : ∀ d, |(digit d : ℝ)| ≤ M)
    (ht : 2 * (q * (M / (1 - q))) < δ)
    (htop : ∀ d, (digit d : ℝ) = M ∨ (digit d : ℝ) ≤ M - δ)
    (hsep : ∀ d, digit d = 0 ∨ δ ≤ |(digit d : ℝ)|) (hg : 0 < M - δ / 2) :
    ∀ n : ℕ, (M - δ / 2) * q ^ n ∉ digitSet q digit := by
  let g := M - δ / 2
  have htail (w : ℕ → α) :
      |q * expansion q digit (fun j => w (j + 1))| ≤ q * (M / (1 - q)) := by
    rw [abs_mul, abs_of_pos hq]
    exact mul_le_mul_of_nonneg_left (expansion_bound hq.le hq' hd _) hq.le
  have hδ : 0 < δ := lt_of_le_of_lt (by positivity) ht
  intro n
  induction n with
  | zero =>
    rw [pow_zero, mul_one]
    rintro ⟨w, hw⟩
    have he := expansion_head hq.le hq' hd w
    have hb := abs_le.mp (htail w)
    rcases htop (w 0) with h | h <;> linarith only [hw, he, hb.1, hb.2, ht, h]
  | succ n ih =>
    rintro ⟨w, hw⟩
    change expansion q digit w = g * q ^ (n + 1) at hw
    have he := expansion_head hq.le hq' hd w
    have hb := abs_le.mp (htail w)
    have hi : 0 < g * q ^ (n + 1) := mul_pos hg (pow_pos hq _)
    have hj : g * q ^ (n + 1) ≤ q * (M / (1 - q)) := by
      rw [show g * q ^ (n + 1) = q * (g * q ^ n) by rw [pow_succ]; ring]
      apply mul_le_mul_of_nonneg_left _ hq.le
      apply (mul_le_of_le_one_right hg.le (pow_le_one₀ hq.le hq'.le)).trans
      have hle : M ≤ M / (1 - q) := (le_div_iff₀ (sub_pos.mpr hq')).2
        (by nlinarith only [hM, hq])
      exact (by dsimp [g]; linarith : g ≤ M).trans hle
    rcases hsep (w 0) with h | h
    · apply ih
      refine ⟨fun j => w (j + 1), ?_⟩
      apply mul_left_cancel₀ hq.ne'
      rw [h, Int.cast_zero, zero_add] at he
      rw [← he, hw, pow_succ]
      ring
    · rcases le_total (0 : ℝ) (digit (w 0) : ℝ) with hsign | hsign
      · rw [abs_of_nonneg hsign] at h
        exact False.elim (by linarith only [he, hw, hj, hb.1, ht, h])
      · rw [abs_of_nonpos hsign] at h
        exact False.elim (by linarith only [he, hw, hi, hb.2, ht, h, hδ])

private def centredDigit (s : ℕ) (d : Fin 3 → Fin (2 * s + 1)) : ℤ :=
  blockDigit (weights (2 * s)) d - (s : ℤ) * (((2 * s : ℕ) : ℤ)^3 + 1)

private lemma centredDigit_bounds {s : ℕ} (hs : 3 ≤ s) (d : Fin 3 → Fin (2 * s + 1)) :
    |(centredDigit s d : ℝ)| ≤ (s : ℝ) * ((((2 * s : ℕ) : ℝ)^3) + 1) := by
  have hb := blockDigit_bounds (by omega : 6 ≤ 2 * s) d
  push_cast at hb
  simp only [centredDigit, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_add,
    Int.cast_pow, Int.cast_one]
  push_cast
  exact abs_le.mpr ⟨by linarith only [hb.1], by linarith only [hb.2]⟩

private lemma centredDigit_top {s : ℕ} (hs : 3 ≤ s) (d : Fin 3 → Fin (2 * s + 1)) :
    let B := ((2 * s : ℕ) : ℝ)
    let M := (s : ℝ) * (B^3 + 1)
    (centredDigit s d : ℝ) = M ∨ (centredDigit s d : ℝ) ≤ M - (B + 1) := by
  let B : ℝ := (2 * s : ℕ)
  let M := (s : ℝ) * (B^3 + 1)
  have hB : 6 ≤ B := by dsimp [B]; exact_mod_cast (by omega : 6 ≤ 2 * s)
  have hI := weights_inequalities hB
  have hk (i : Fin 3) : B + 1 ≤ (weights (2 * s) i : ℝ) := by
    have hp : 0 ≤ B / 2 := by positivity
    have hp' : 0 ≤ B * (B - 1) := mul_nonneg (by positivity) (by linarith)
    fin_cases i
    · change B + 1 ≤ (weights (2 * s) 0 : ℝ)
      simpa only [weights, Matrix.cons_val_zero, Int.cast_mul, Int.cast_pow, Int.cast_sub,
        Int.cast_natCast, Int.cast_one] using hI.2.2.1.trans
          (sub_le_self _ (mul_nonneg hp (by linarith)))
    · change B + 1 ≤ (weights (2 * s) 1 : ℝ)
      simpa [weights, ← show ((2 * s : ℕ) : ℝ) = B from rfl] using hI.2.2.2.trans
          (sub_le_self _ (mul_nonneg hp (by linarith)))
    · change B + 1 ≤ (weights (2 * s) 2 : ℝ)
      simp [weights, B]
  have hM : M - (centredDigit s d : ℝ) =
      ∑ i, (B - (d i).val) * (weights (2 * s) i : ℝ) := by
    simp only [centredDigit, blockDigit, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
      Int.cast_add, Int.cast_pow, Int.cast_one, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      weights_sum, M, B]
    push_cast
    ring
  have hdle (i : Fin 3) : ((d i).val : ℝ) ≤ B := by
    dsimp [B]
    exact_mod_cast Nat.le_of_lt_succ (d i).isLt
  by_cases h : ∀ i, (d i).val = 2 * s
  · left
    have hz : ∑ i : Fin 3, (B - (d i).val) * (weights (2 * s) i : ℝ) = 0 := by
      simp [h, B]
    linarith only [hM, hz]
  · right
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hi' : (d i).val + 1 ≤ 2 * s := by have := (d i).isLt; omega
    have hdiff : 1 ≤ B - (d i).val := by
      have hi'' : ((d i).val : ℝ) + 1 ≤ B := by dsimp [B]; exact_mod_cast hi'
      linarith
    have hw : 0 ≤ (weights (2 * s) i : ℝ) := by linarith [hk i]
    have hterm : B + 1 ≤ (B - (d i).val) * (weights (2 * s) i : ℝ) :=
      (hk i).trans (le_mul_of_one_le_left hw hdiff)
    have hsum := Finset.single_le_sum
      (f := fun i : Fin 3 => (B - (d i).val) * (weights (2 * s) i : ℝ))
      (fun j _ => mul_nonneg (sub_nonneg.mpr (hdle j)) (by linarith [hk j])) (Finset.mem_univ i)
    linarith only [hM, hterm, hsum]

private lemma abs_add_lower (x y : ℝ) : |x| - |y| ≤ |x + y| := by
  have h := abs_add_le (x + y) (-y)
  rw [add_neg_cancel_right, abs_neg] at h
  linarith

private lemma centredDigit_separation {s : ℕ} (hs : 3 ≤ s) (d : Fin 3 → Fin (2 * s + 1)) :
    centredDigit s d = 0 ∨ (((2 * s : ℕ) : ℝ) + 1) ≤ |(centredDigit s d : ℝ)| := by
  let B : ℝ := (2 * s : ℕ)
  let a (i : Fin 3) : ℝ := (d i).val - (s : ℝ)
  let k (i : Fin 3) : ℝ := weights (2 * s) i
  have hB : 6 ≤ B := by dsimp [B]; exact_mod_cast (by omega : 6 ≤ 2 * s)
  have hsk : (s : ℝ) = B / 2 := by simp [B]
  have hk (i : Fin 3) : 0 ≤ k i := by dsimp [k]; exact_mod_cast (weights_pos (by omega : 6 ≤ 2 * s) i).le
  have ha (i : Fin 3) : |a i| ≤ (s : ℝ) := by
    have hi : ((d i).val : ℝ) ≤ B := by dsimp [B]; exact_mod_cast Nat.le_of_lt_succ (d i).isLt
    have hi' : 0 ≤ ((d i).val : ℝ) := Nat.cast_nonneg _
    exact abs_le.mpr ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have he (i : Fin 3) : a i = 0 ∨ 1 ≤ |a i| := by
    let z : ℤ := (d i).val - (s : ℤ)
    have hz : a i = (z : ℝ) := by simp [a, z]
    rw [hz]
    by_cases hz' : z = 0
    · simp [hz']
    · right
      have h : 1 ≤ |z| := by
        rcases le_total 0 z with hh | hh
        · rw [abs_of_nonneg hh]; omega
        · rw [abs_of_nonpos hh]; omega
      exact_mod_cast h
  have hd : (centredDigit s d : ℝ) = a 0 * k 0 + (a 1 * k 1 + a 2 * k 2) := by
    simp only [centredDigit, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_add,
      Int.cast_pow, Int.cast_one, blockDigit, Fin.sum_univ_three, a, k]
    have hw := weights_sum (2 * s)
    rw [Fin.sum_univ_three] at hw
    rw [← hw]
    ring
  have hI := weights_inequalities hB
  have hlead0 : B + 1 ≤ k 0 - (s : ℝ) * (k 1 + k 2) := by
    rw [hsk]
    simpa [k, weights, B] using hI.2.2.1
  have hlead1 : B + 1 ≤ k 1 - (s : ℝ) * k 2 := by
    rw [hsk]
    simpa [k, weights, B] using hI.2.2.2
  have hlead2 : B + 1 = k 2 := by simp [k, weights, B]
  have hu (i : Fin 3) : |a i * k i| ≤ (s : ℝ) * k i := by
    rw [abs_mul, abs_of_nonneg (hk i)]
    exact mul_le_mul_of_nonneg_right (ha i) (hk i)
  have hl (i : Fin 3) (hi : 1 ≤ |a i|) : k i ≤ |a i * k i| := by
    rw [abs_mul, abs_of_nonneg (hk i)]
    exact le_mul_of_one_le_left (hk i) hi
  rcases he 0 with h0 | h0
  · rcases he 1 with h1 | h1
    · rcases he 2 with h2 | h2
      · left
        exact_mod_cast (show (centredDigit s d : ℝ) = 0 by simp [hd, h0, h1, h2])
      · right
        rw [hd, h0, h1, zero_mul, zero_add, zero_mul, zero_add, hlead2]
        exact hl 2 h2
    · right
      rw [hd, h0, zero_mul, zero_add]
      have h := abs_add_lower (a 1 * k 1) (a 2 * k 2)
      linarith only [h, hl 1 h1, hu 2, hlead1]
  · right
    rw [hd]
    have h := abs_add_lower (a 0 * k 0) (a 1 * k 1 + a 2 * k 2)
    have ht := abs_add_le (a 1 * k 1) (a 2 * k 2)
    linarith only [h, ht, hl 0 h0, hu 1, hu 2, hlead0]

end CentreGap


section Normalization

private lemma scaled_weights_sum (b : ℕ) (c : ℝ) :
    (∑ i, c * (weights b i : ℝ)) = c * ((b : ℝ)^3 + 1) := by
  rw [← Finset.mul_sum, weights_sum]

private lemma weightedBlock_fast {s : ℕ} (hs : 3 ≤ s) {q c : ℝ}
    (hq : 0 < q) (hq' : q < 1) (hc : 0 < c)
    (ht : q * ((((2 * s : ℕ) : ℝ)^3 + 1) / (1 - q)) < ((2 * s : ℕ) : ℝ) + 1) :
    ∀ n, tail (blockTerm q (fun i => c * (weights (2 * s) i : ℝ))) n <
      blockTerm q (fun i => c * (weights (2 * s) i : ℝ)) n := by
  let B : ℝ := (2 * s : ℕ)
  let T := q * ((B^3 + 1) / (1 - q))
  let k (i : Fin 3) : ℝ := weights (2 * s) i
  let a := blockTerm q (fun i => c * k i)
  have hB : 6 ≤ B := by dsimp [B]; exact_mod_cast (by omega : 6 ≤ 2 * s)
  have h := weights_inequalities hB
  have hhalf : 1 ≤ B / 2 := by linarith
  have hk (i : Fin 3) : 0 ≤ k i := by dsimp [k]; exact_mod_cast (weights_pos (by omega : 6 ≤ 2 * s) i).le
  have hk₂ : k 2 = B + 1 := by simp [k, weights, B]
  have h₀ : B + 1 ≤ k 0 - (B / 2) * (k 1 + k 2) := by
    simpa [k, weights, B] using h.2.2.1
  have h₁ : B + 1 ≤ k 1 - (B / 2) * k 2 := by
    simpa [k, weights, B] using h.2.2.2
  have hfast₀ : k 1 + k 2 + T < k 0 := by
    have hle := le_mul_of_one_le_left (add_nonneg (hk 1) (hk 2)) hhalf
    change T < B + 1 at ht
    linarith only [hle, h₀, ht]
  have hfast₁ : k 2 + T < k 1 := by
    have hle := le_mul_of_one_le_left (hk 2) hhalf
    linarith only [hle, h₁, (show T < B + 1 from ht)]
  have hfast₂ : T < k 2 := hk₂ ▸ ht
  have ha : Summable a := (blockTerm_hasSum hq.le hq' _).summable
  intro j
  obtain ⟨⟨n, i⟩, rfl⟩ := (Nat.divModEquiv 3).symm.surjective j
  change tail a (n * 3 + i.val) < a (n * 3 + i.val)
  rw [Nat.mul_comm n 3]
  have hat (i : Fin 3) : a (3 * n + i.val) = c * k i * q ^ n := blockTerm_at q _ n i
  have htail : tail a (3 * n + 2) = (c * q ^ n) * T := by
    change tail (blockTerm q (fun i => c * (weights (2 * s) i : ℝ))) (3 * n + 2) = _
    rw [blockTail_last hq.le hq', scaled_weights_sum, pow_succ]
    dsimp [T, B]
    ring
  have hp : 0 < c * q ^ n := mul_pos hc (pow_pos hq _)
  have hat₀ : a (3 * n + 0) = c * k 0 * q ^ n := hat 0
  have hat₁ : a (3 * n + 1) = c * k 1 * q ^ n := hat 1
  have hat₂ : a (3 * n + 2) = c * k 2 * q ^ n := hat 2
  fin_cases i
  · change tail a (3 * n + 0) < a (3 * n + 0)
    rw [tail_step ha (3 * n + 0), tail_step ha (3 * n + 1), htail]
    change a (3 * n + 1) + (a (3 * n + 2) + c * q ^ n * T) < a (3 * n + 0)
    rw [hat₀, hat₁, hat₂]
    nlinarith only [mul_lt_mul_of_pos_left hfast₀ hp]
  · change tail a (3 * n + 1) < a (3 * n + 1)
    rw [tail_step ha (3 * n + 1), htail]
    change a (3 * n + 2) + c * q ^ n * T < a (3 * n + 1)
    rw [hat₁, hat₂]
    nlinarith only [mul_lt_mul_of_pos_left hfast₁ hp]
  · change tail a (3 * n + 2) < a (3 * n + 2)
    rw [htail, hat₂]
    nlinarith only [mul_lt_mul_of_pos_left hfast₂ hp]

private lemma expansion_centred {s : ℕ} (hs : 3 ≤ s) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (w : ℕ → Fin 3 → Fin (2 * s + 1)) :
    expansion q (centredDigit s) w = expansion q (blockDigit (weights (2 * s))) w -
      ((s : ℝ) * (((2 * s : ℕ) : ℝ)^3 + 1)) / (1 - q) := by
  let M := (s : ℝ) * (((2 * s : ℕ) : ℝ)^3 + 1)
  have hgeo := (hasSum_geometric_of_lt_one hq hq').mul_left M
  have hnon (d : Fin 3 → Fin (2 * s + 1)) :=
    blockDigit_bounds (by omega : 6 ≤ 2 * s) d
  have hd (d : Fin 3 → Fin (2 * s + 1)) : |(blockDigit (weights (2 * s)) d : ℝ)| ≤
      (↑(2 * s) : ℝ) * (((2 * s : ℕ) : ℝ)^3 + 1) := by
    rw [abs_of_nonneg (hnon d).1]
    exact (hnon d).2
  unfold expansion
  rw [show M / (1 - q) = _ from (hgeo.tsum_eq.trans (div_eq_mul_inv _ _).symm).symm,
    ← (digitTerm_summable hq hq' hd w).tsum_sub hgeo.summable]
  apply tsum_congr
  intro n
  simp only [digitTerm, centredDigit, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Int.cast_add, Int.cast_pow, Int.cast_one, M]
  ring

private lemma firstTerm_fast {a : ℕ → ℝ} {lam : ℝ}
    (ha : HasSum a lam) (hlam : lam < 1 / 2) (hf : ∀ n, tail a n < a n) :
    ∀ n, tail (consTerm (1 - lam) a) n < consTerm (1 - lam) a n := by
  intro n
  cases n with
  | zero =>
    have he : tail (consTerm (1 - lam) a) 0 = ∑' j, a j := by
      unfold tail
      apply tsum_congr
      intro j
      rw [show 0 + 1 + j = j + 1 by omega, consTerm]
    rw [he, ha.tsum_eq, consTerm]
    linarith
  | succ n =>
    have he : tail (consTerm (1 - lam) a) (n + 1) = tail a n := by
      unfold tail
      apply tsum_congr
      intro j
      rw [show n + 1 + 1 + j = (n + 1 + j) + 1 by omega, consTerm]
    rw [he, consTerm]
    exact hf n

private lemma expansion_nonneg {α : Type} {q : ℝ} {digit : α → ℤ} (hq : 0 ≤ q)
    (hD : ∀ d, 0 ≤ (digit d : ℝ)) (w : ℕ → α) : 0 ≤ expansion q digit w := by
  exact tsum_nonneg fun n => mul_nonneg (hD _) (pow_nonneg hq _)

private lemma interior_small_positive {α : Type} {q M L : ℝ} {digit : α → ℤ}
    (hq : 0 < q) (hq' : q < 1) (hL : 0 < L) (hd : ∀ d, |(digit d : ℝ)| ≤ M)
    (hD : ∀ d, 0 ≤ (digit d : ℝ)) (d0 : α) (h0 : digit d0 = 0)
    (hK : (interior (digitSet q digit)).Nonempty) :
    ∃ u ∈ interior (L • digitSet q digit), 0 < u ∧ u < 1 / 2 := by
  let K := digitSet q digit
  have hnon : K ⊆ Ici 0 := by
    rintro _ ⟨w, rfl⟩
    exact expansion_nonneg hq.le hD w
  obtain ⟨x, hx⟩ := hK
  have hxpos : 0 < x := by simpa using interior_mono hnon hx
  have hsub : q • K ⊆ K := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := mem_smul_set.mp hz
    simpa [h0] using prepend_mem hq.le hq' hd d0 ha
  have hiter (n : ℕ) : q ^ n * x ∈ interior K := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      apply interior_mono hsub
      rw [interior_smul₀ hq.ne']
      refine mem_smul_set.mpr ⟨_, ih, ?_⟩
      change q * (q ^ n * x) = _
      rw [pow_succ]
      ring
  have hlim : Tendsto (fun n : ℕ => L * (q ^ n * x)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').mul_const x)
  obtain ⟨n, hn⟩ := (hlim.eventually_mem (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  refine ⟨L * (q ^ n * x), ?_, by positivity, hn⟩
  rw [interior_smul₀ hL.ne']
  exact mem_smul_set.mpr ⟨_, hiter n, rfl⟩

end Normalization


private lemma unique_central_branch {S lam J z y : ℝ}
    (hhead : 0 < 1 - lam) (hz : z ∈ Icc 0 (2 * S * lam))
    (hy : y ∈ Ioo (S - (1 - lam * (S + 1))) (S + (1 - lam * (S + 1))))
    (he : J * (1 - lam) + z = y) (hj : J ≤ S - 1 ∨ J = S ∨ S + 1 ≤ J) :
    J = S := by
  rcases hj with hj | hj | hj
  · have hle := mul_le_mul_of_nonneg_right hj hhead.le
    have hbound := hy.1
    nlinarith only [he, hle, hbound, hz.2]
  · exact hj
  · have hle := mul_le_mul_of_nonneg_right hj hhead.le
    have hbound := hy.2
    nlinarith only [he, hle, hbound, hz.1]

/-- One counterexample for each admissible odd power, realized by an indexed series. -/
private theorem counterexample (p : ℕ) (hp : 5 ≤ p) (hodd : Odd p) :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ HasSum a 1 ∧ (∀ n, tail a n < a n) ∧
      (p : ℝ) / 2 ∈ interior (minkowski p (achievement a)) ∧
      ((p : ℝ) + 1) / 2 ∉ interior (minkowski (p + 1) (achievement a)) := by
  obtain ⟨t, ht⟩ := hodd
  let s := t + 1
  have hs : 3 ≤ s := by dsimp [s]; omega
  have hpb : p + 1 = 2 * s := by dsimp [s]; omega
  have hsb : s ≤ p := by dsimp [s]; omega
  have hb : 6 ≤ 2 * s := by omega
  let B : ℝ := (2 * s : ℕ)
  let A := B^3 + 1
  let N : ℤ := ((2 * s : ℕ) : ℤ)^3
  have hN : (N : ℝ) = B^3 := by simp [N, B]
  have hB : 6 ≤ B := by dsimp [B]; exact_mod_cast hb
  have hS : 3 ≤ (s : ℝ) := by exact_mod_cast hs
  have hBs : B = 2 * (s : ℝ) := by simp [B]
  have hBp : B = (p : ℝ) + 1 := by dsimp [B]; exact_mod_cast hpb.symm
  have hi := weights_inequalities hB
  have hNlarge : 1 < (N : ℝ) := hN ▸ hi.1
  let q : ℝ := 1 / (N : ℝ)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq' : q < 1 := (div_lt_one (by positivity)).2 hNlarge
  have hA : 0 < A := by dsimp [A]; positivity
  have hτ : B * (q * (A / (1 - q))) < B + 1 := by
    have he : B * (q * (A / (1 - q))) = B * (B^3 + 1) / (B^3 - 1) := by
      dsimp [q, A]
      rw [hN]
      have hn : B^3 ≠ 0 := by linarith only [hi.1]
      have hd : 1 - 1 / B^3 ≠ 0 := by
        have h : 1 / B^3 < 1 := (div_lt_one (by positivity)).2 hi.1
        linarith
      field_simp
    rw [he]
    exact hi.2.1
  let L := (1 - q) / A
  have hL : 0 < L := div_pos (sub_pos.mpr hq') hA
  have hLnorm : L * (A / (1 - q)) = 1 := by
    dsimp [L]
    field_simp
  let digit : (Fin 3 → Fin (p + 1)) → ℤ := blockDigit (weights (2 * s))
  let K := digitSet q digit
  have hd (d : Fin 3 → Fin (p + 1)) : |(digit d : ℝ)| ≤ (p : ℝ) * A := by
    rw [abs_of_nonneg (blockDigit_bounds hb d).1]
    exact (blockDigit_bounds hb d).2
  have hres (z : ℤ) : ∃ d k, z = digit d + N * k := by
    obtain ⟨d, k, hk⟩ := weights_residue (p := p) z
    exact ⟨d, k, by simpa only [hpb] using hk⟩
  have hzero : digit (fun _ => 0) = 0 := by simp [digit, blockDigit]
  have hK : (interior K).Nonempty := residue_interior hNlarge hd (fun _ => 0) hzero hres
  obtain ⟨u, hu, hu0, hu1⟩ := interior_small_positive hq hq' hL hd
    (fun d => (blockDigit_bounds hb d).1) (fun _ => 0) hzero hK
  let lam := 1 / (B - 2 * u)
  have hden : 0 < B - 2 * u := by linarith
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hlamden : lam * (B - 2 * u) = 1 := by dsimp [lam]; field_simp
  have hlams : lam * ((s : ℝ) + 1) < 1 := by
    have hlt : (s : ℝ) + 1 < B - 2 * u := by linarith only [hBs, hu1, hS]
    simpa only [hlamden] using mul_lt_mul_of_pos_left hlt hlam
  have hlamhalf : lam < 1 / 2 := by
    have hle := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ (s : ℝ) + 1 by linarith) hlam.le
    linarith only [hle, hlams]
  have hhead : 0 < 1 - lam := by linarith
  let c := lam * L
  have hc : 0 < c := mul_pos hlam hL
  have hcnorm : c * (A / (1 - q)) = lam := by rw [show c = lam * L from rfl, mul_assoc, hLnorm, mul_one]
  let a := blockTerm q fun i => c * (weights (2 * s) i : ℝ)
  have ha : HasSum a lam := by
    have hsum := blockTerm_hasSum hq.le hq' (fun i => c * (weights (2 * s) i : ℝ))
    rw [scaled_weights_sum, mul_div_assoc, hcnorm] at hsum
    exact hsum
  have hap (n : ℕ) : 0 < a n := mul_pos
    (mul_pos hc (by exact_mod_cast weights_pos hb ((Nat.divModEquiv 3 n).2))) (pow_pos hq _)
  have hall : HasSum (consTerm (1 - lam) a) 1 := by
    convert consTerm_hasSum (h := 1 - lam) ha using 1
    ring
  have hfast : ∀ n, tail a n < a n := by
    apply weightedBlock_fast hs hq hq' hc
    have hnon : 0 ≤ q * (A / (1 - q)) := by positivity
    have hle := le_mul_of_one_le_left hnon (show 1 ≤ B by linarith)
    exact hle.trans_lt hτ
  refine ⟨consTerm (1 - lam) a, ?_, hall, firstTerm_fast ha hlamhalf hfast, ?_, ?_⟩
  · intro n
    cases n with
    | zero => exact hhead
    | succ n => exact hap n
  · let e := (Homeomorph.mulLeft₀ lam hlam.ne').trans (Homeomorph.addRight ((s : ℝ) * (1 - lam)))
    have hex (x : ℝ) : e x = lam * x + (s : ℝ) * (1 - lam) := rfl
    have hsub : e '' (L • K) ⊆ minkowski p (achievement (consTerm (1 - lam) a)) := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨_, ⟨w, rfl⟩, rfl⟩ := mem_smul_set.mp hx
      apply (minkowski_cons ha.summable (fun n => (hap n).le) hhead.le p).mpr
      refine ⟨⟨s, by omega⟩, c * expansion q digit w,
        (block_minkowski hq.le hq' hc.le _ (fun i => (weights_pos hb i).le) p).mpr ⟨w, rfl⟩, ?_⟩
      rw [hex]
      change (s : ℝ) * (1 - lam) + c * expansion q digit w =
        lam * (L * expansion q digit w) + (s : ℝ) * (1 - lam)
      dsimp [c]
      ring
    apply interior_mono hsub
    rw [← e.image_interior]
    refine ⟨u, hu, ?_⟩
    rw [hex]
    nlinarith only [hBs, hBp, hlamden, congrArg (lam * ·) hBs]
  · rw [hpb]
    change ((p : ℝ) + 1) / 2 ∉ interior (minkowski (2 * s) (achievement (consTerm (1 - lam) a)))
    rw [← hBp, hBs, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    let M := (s : ℝ) * A
    let g := M - (B + 1) / 2
    have hM : 0 < M := mul_pos (by linarith) hA
    have hg : 0 < g := by
      have hle : B + 1 ≤ A := by
        have hsq : 0 ≤ B^2 - 1 := by nlinarith
        have hcub : B ≤ B^3 := by nlinarith [mul_nonneg (show 0 ≤ B by linarith) hsq]
        dsimp [A]
        linarith
      have hM' : A ≤ M := le_mul_of_one_le_left hA.le (by linarith)
      dsimp [g]
      linarith only [hM', hle, hA]
    have htail : 2 * (q * (M / (1 - q))) < B + 1 := by
      calc
        _ = B * (q * (A / (1 - q))) := by dsimp [M]; rw [hBs]; ring
        _ < _ := hτ
    have hgap (n : ℕ) : g * q ^ n ∉ digitSet q (centredDigit s) :=
      digitSet_gap hq hq' hM (centredDigit_bounds hs) htail
        (centredDigit_top hs) (centredDigit_separation hs) hg n
    let ε := 1 - lam * ((s : ℝ) + 1)
    have hε : 0 < ε := sub_pos.mpr hlams
    let y (n : ℕ) := (s : ℝ) + c * (g * q ^ n)
    have hlim : Tendsto y atTop (𝓝 (s : ℝ)) := by
      simpa [y] using tendsto_const_nhds.add (tendsto_const_nhds.mul
        (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq')))
    intro hint
    have hwindow : Ioo ((s : ℝ) - ε) ((s : ℝ) + ε) ∈ 𝓝 (s : ℝ) :=
      Ioo_mem_nhds (by linarith) (by linarith)
    obtain ⟨n, hn, hw⟩ := ((hlim.eventually_mem (mem_interior_iff_mem_nhds.mp hint)).and
      (hlim.eventually_mem hwindow)).exists
    obtain ⟨j, z, hz, hzy⟩ := (minkowski_cons ha.summable (fun n => (hap n).le) hhead.le (2 * s)).mp hn
    obtain ⟨w, he⟩ := (block_minkowski hq.le hq' hc.le _ (fun i => (weights_pos hb i).le) (2 * s)).mp hz
    have hw0 (d : Fin 3 → Fin (2 * s + 1)) : 0 ≤ (blockDigit (weights (2 * s)) d : ℝ) :=
      (blockDigit_bounds hb d).1
    have hwd (d : Fin 3 → Fin (2 * s + 1)) : |(blockDigit (weights (2 * s)) d : ℝ)| ≤ B * A := by
      rw [abs_of_nonneg (hw0 d)]
      exact (blockDigit_bounds hb d).2
    have hzrange : z ∈ Icc 0 (2 * (s : ℝ) * lam) := by
      rw [← he]
      refine ⟨mul_nonneg hc.le (expansion_nonneg hq.le hw0 w), ?_⟩
      have hbound := (abs_le.mp (expansion_bound hq.le hq' hwd w)).2
      calc
        _ ≤ c * (B * A / (1 - q)) := mul_le_mul_of_nonneg_left hbound hc.le
        _ = _ := by rw [hBs, show c * (2 * (s : ℝ) * A / (1 - q)) =
          2 * (s : ℝ) * (c * (A / (1 - q))) by ring, hcnorm]
    have hj : (j.val : ℝ) ≤ (s : ℝ) - 1 ∨ (j.val : ℝ) = s ∨ (s : ℝ) + 1 ≤ j.val := by
      have h : j.val + 1 ≤ s ∨ j.val = s ∨ s + 1 ≤ j.val := by omega
      rcases h with h | h | h
      · left
        have h' : (j.val : ℝ) + 1 ≤ s := by exact_mod_cast h
        linarith
      · exact Or.inr (Or.inl (by exact_mod_cast h))
      · exact Or.inr (Or.inr (by exact_mod_cast h))
    have hjs := unique_central_branch hhead hzrange hw hzy hj
    apply hgap n
    refine ⟨w, ?_⟩
    apply mul_left_cancel₀ hc.ne'
    rw [expansion_centred hs hq.le hq', mul_sub]
    have hnorm : c * ((s : ℝ) * A / (1 - q)) = (s : ℝ) * lam := by
      rw [← hcnorm]
      ring
    change c * expansion q (blockDigit (weights (2 * s))) w -
      c * ((s : ℝ) * A / (1 - q)) = _
    rw [he, hnorm]
    rw [hjs] at hzy
    dsimp [y] at hzy
    linarith only [hzy]

/-- The first implication of Question 4.8 is false for every odd power at least five. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨a, hpos, hsum, hfast, hodd, heven⟩ := counterexample 5 (by decide) (by decide)
  exact heven (h 5 (by decide) (by decide) a hpos hsum.summable hsum.tsum_eq hfast hodd)

end
end D5.S3.Topology.Measures.MarchwickiOddCentre
