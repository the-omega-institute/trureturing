/- GID: D5/S3/Topology/Measures/MarchwickiCentreGap
   generality: I
   mirror-B: D5/B/S3/Topology/Measures/MarchwickiCentreGap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Topology/Measures/MarchwickiCentreGap.claim; result=D5/S3/Topology/Measures/MarchwickiCentreGap.result; claim=D5/S3/Topology/Measures/MarchwickiCentreGap.claim
   digest: The eventual strict running-gap condition does not force interior at zero. -/

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Data.Set.BoolIndicator
import Mathlib.Tactic

/-!
# Marchwicki's Question 5.1

The paper identifies central Cantor sets with normalized fast-convergent
achievement sets. For their differences it uses the equivalent Cantorval
criterion of nonempty interior and failure to be a finite union of intervals,
via the doubled sequence and translation.

Source: Jacek Marchwicki, arXiv:2612.25562v1, §§1.1, 1.3–1.4 and Question 5.1.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter
open scoped Pointwise Topology

namespace D5.S3.Topology.Measures.MarchwickiCentreGap

noncomputable section

private def tail (x : ℕ → ℝ) (n : ℕ) : ℝ := ∑' j : ℕ, x (n + 1 + j)

private def runningGap (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (Finset.range (n + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
    (fun i => x i - tail x i)

private def achievement (x : ℕ → ℝ) : Set ℝ :=
  {y | ∃ s : Set ℕ, HasSum (fun i : s => x i.val) y}

private def finiteIntervals (s : Set ℝ) : Prop :=
  ∃ (m : ℕ) (pieces : Fin m → Set ℝ),
    (∀ i, (pieces i).OrdConnected) ∧ s = ⋃ i, pieces i

/-- The full implication in Question 5.1, indexed from zero. -/
def claim : Prop :=
  ∀ x : ℕ → ℝ, (∀ n, 0 < x n) → Summable x → (∑' n, x n) = 1 →
    (∀ n, tail x n < x n) →
    let C := achievement x
    (interior (C - C)).Nonempty → ¬ finiteIntervals (C - C) →
    (∃ N : ℕ, ∀ n ≥ N, runningGap x n < tail x n) → 0 ∈ interior (C - C)

private def q : ℝ := 1 / 9

private lemma q_pos : 0 < q := by norm_num [q]
private lemma q_lt_one : q < 1 := by norm_num [q]

private def terms (i : ℕ) : ℝ :=
  (if i % 2 = 0 then 60 / 13 else 44 / 13) * q ^ (i / 2 + 1)

private lemma terms_even (n : ℕ) : terms (2 * n) = (60 / 13) * q ^ (n + 1) := by
  have hd : 2 * n / 2 = n := by omega
  have hm : 2 * n % 2 = 0 := by omega
  simp [terms, hd, hm]

private lemma terms_odd (n : ℕ) : terms (2 * n + 1) = (44 / 13) * q ^ (n + 1) := by
  have hd : (2 * n + 1) / 2 = n := by omega
  have hm : (2 * n + 1) % 2 = 1 := by omega
  simp [terms, hd, hm]

private lemma terms_pos (i : ℕ) : 0 < terms i := by
  unfold terms
  split <;> exact mul_pos (by norm_num) (pow_pos q_pos _)

private lemma terms_hasSum_shift (n : ℕ) : HasSum (fun i : ℕ => terms (2 * n + i)) (q ^ n) := by
  have hg := hasSum_geometric_of_lt_one q_pos.le q_lt_one
  have he : HasSum (fun j : ℕ => terms (2 * n + 2 * j))
      (((60 / 13) * q ^ (n + 1)) * (1 - q)⁻¹) := by
    have heq (j : ℕ) : terms (2 * n + 2 * j) = ((60 / 13) * q ^ (n + 1)) * q ^ j := by
      rw [show 2 * n + 2 * j = 2 * (n + j) by omega, terms_even,
        show n + j + 1 = (n + 1) + j by omega, pow_add, mul_assoc]
    simp_rw [heq]
    exact hg.mul_left _
  have ho : HasSum (fun j : ℕ => terms (2 * n + (2 * j + 1)))
      (((44 / 13) * q ^ (n + 1)) * (1 - q)⁻¹) := by
    have heq (j : ℕ) : terms (2 * n + (2 * j + 1)) = ((44 / 13) * q ^ (n + 1)) * q ^ j := by
      rw [show 2 * n + (2 * j + 1) = 2 * (n + j) + 1 by omega, terms_odd,
        show n + j + 1 = (n + 1) + j by omega, pow_add, mul_assoc]
    simp_rw [heq]
    exact hg.mul_left _
  have hv : ((60 / 13) * q ^ (n + 1)) * (1 - q)⁻¹ +
      ((44 / 13) * q ^ (n + 1)) * (1 - q)⁻¹ = q ^ n := by
    rw [pow_succ]
    norm_num [q]
    ring
  exact hv ▸ HasSum.even_add_odd (f := fun i => terms (2 * n + i)) he ho

private lemma terms_hasSum : HasSum terms 1 := by
  simpa using terms_hasSum_shift 0

private lemma tail_odd (n : ℕ) : tail terms (2 * n + 1) = q ^ (n + 1) := by
  unfold tail
  simpa only [show 2 * n + 1 + 1 = 2 * (n + 1) by omega]
    using (terms_hasSum_shift (n + 1)).tsum_eq

private lemma tail_even (n : ℕ) : tail terms (2 * n) = (57 / 13) * q ^ (n + 1) := by
  have hs : Summable (fun j : ℕ => terms (2 * n + 1 + j)) := by
    simpa only [Nat.add_comm (2 * n + 1)] using
      (summable_nat_add_iff (2 * n + 1)).2 terms_hasSum.summable
  unfold tail
  rw [hs.tsum_eq_zero_add]
  have hshift : (∑' j : ℕ, terms (2 * n + 1 + (j + 1))) = tail terms (2 * n + 1) := by
    unfold tail
    apply tsum_congr
    intro j
    congr 1
    omega
  rw [Nat.add_zero, hshift]
  rw [terms_odd, tail_odd]
  ring

private lemma terms_fast_and_smallGap (i : ℕ) :
    tail terms i < terms i ∧ runningGap terms i < tail terms i := by
  let n := i / 2
  have hn : 2 * n ≤ i := by dsimp [n]; omega
  have hi : i = 2 * n ∨ i = 2 * n + 1 := by dsimp [n]; omega
  have hm : runningGap terms i ≤ terms (2 * n) - tail terms (2 * n) :=
    Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  rw [terms_even, tail_even] at hm
  have hp := pow_pos q_pos (n + 1)
  rcases hi with hi | hi
  · rw [hi] at hm
    rw [hi, terms_even, tail_even]
    constructor <;> linarith
  · rw [hi] at hm
    rw [hi, terms_odd, tail_odd]
    constructor <;> linarith

private def digit : Fin 9 → ℤ := ![0, -26, 11, -15, 4, -4, 15, -11, 26]

private def digitTerm (w : ℕ → Fin 9) (n : ℕ) : ℝ := (digit (w n) : ℝ) * q ^ n
private def expansion (w : ℕ → Fin 9) : ℝ := ∑' n, digitTerm w n
private def K : Set ℝ := range expansion

private lemma digit_bound : ∀ d : Fin 9, |digit d| ≤ 26 := by decide

private lemma digitTerm_bound (w : ℕ → Fin 9) (n : ℕ) :
    ‖digitTerm w n‖ ≤ 26 * q ^ n := by
  rw [digitTerm, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg q_pos.le _)]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg q_pos.le _)
  exact_mod_cast digit_bound (w n)

private lemma expansion_summable (w : ℕ → Fin 9) : Summable (digitTerm w) :=
  ((summable_geometric_of_lt_one q_pos.le q_lt_one).mul_left 26).of_norm_bounded
    (digitTerm_bound w)

private lemma K_compact : IsCompact K := by
  apply isCompact_range
  refine continuous_tsum (fun n => ?_)
    ((summable_geometric_of_lt_one q_pos.le q_lt_one).mul_left 26) (fun n w => digitTerm_bound w n)
  exact ((continuous_of_discreteTopology (f := fun d : Fin 9 => (digit d : ℝ))).comp
    (continuous_apply n)).mul continuous_const

private lemma expansion_head (w : ℕ → Fin 9) :
    expansion w = (digit (w 0) : ℝ) + q * expansion (fun n => w (n + 1)) := by
  rw [expansion, (expansion_summable w).tsum_eq_zero_add]
  simp only [digitTerm, pow_zero, mul_one, expansion, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  rw [pow_succ]
  ring

private def prepend (d : Fin 9) (w : ℕ → Fin 9) : ℕ → Fin 9
  | 0 => d
  | n + 1 => w n

private lemma prepend_mem (d : Fin 9) {y : ℝ} (hy : y ∈ K) :
    (digit d : ℝ) + q * y ∈ K := by
  obtain ⟨w, rfl⟩ := hy
  exact ⟨prepend d w, expansion_head (prepend d w)⟩

private lemma zero_mem_K : (0 : ℝ) ∈ K := by
  refine ⟨fun _ => 0, ?_⟩
  simp [expansion, digitTerm, digit]

private lemma K_bound {y : ℝ} (hy : y ∈ K) : |y| ≤ 117 / 4 := by
  obtain ⟨w, rfl⟩ := hy
  have hg := (hasSum_geometric_of_lt_one q_pos.le q_lt_one).mul_left 26
  have hv : (26 : ℝ) * (1 - q)⁻¹ = 117 / 4 := by norm_num [q]
  rw [hv] at hg
  rw [← Real.norm_eq_abs]
  exact tsum_of_norm_bounded hg (digitTerm_bound w)

private def A : Set ℝ := q • K
private def T : Set ℝ := A + range ((↑) : ℤ → ℝ)

private lemma A_compact : IsCompact A := K_compact.smul q

private lemma int_mem_T (z : ℤ) : (z : ℝ) ∈ T := by
  refine ⟨0, ?_, z, mem_range_self z, zero_add _⟩
  exact mem_smul_set.mpr ⟨0, zero_mem_K, smul_zero _⟩

private lemma digit_residue (d : Fin 9) : digit d % 9 = (d.val : ℤ) := by
  have h : ∀ d : Fin 9, digit d % 9 = (d.val : ℤ) := by decide
  exact h d

private lemma T_scale {x : ℝ} (hx : x ∈ T) : q * x ∈ T := by
  obtain ⟨a, ha, _, ⟨z, rfl⟩, rfl⟩ := hx
  obtain ⟨y, hy, hay⟩ := mem_smul_set.mp ha
  change q * y = a at hay
  let d : Fin 9 := ⟨(z % 9).toNat, by
    have h₁ := Int.emod_nonneg z (by decide : (9 : ℤ) ≠ 0)
    have h₂ := Int.emod_lt_of_pos z (by decide : (0 : ℤ) < 9)
    omega⟩
  have hd : digit d % 9 = z % 9 := by
    rw [digit_residue]
    exact Int.toNat_of_nonneg (Int.emod_nonneg z (by decide))
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hd.symm)
  have hcast : (z : ℝ) - (digit d : ℝ) = 9 * (k : ℝ) := by exact_mod_cast hk
  refine ⟨q * ((digit d : ℝ) + q * y), ?_, k, mem_range_self k, ?_⟩
  · exact mem_smul_set.mpr ⟨_, prepend_mem d hy, rfl⟩
  · rw [← hay]
    unfold q
    linarith only [hcast]

private lemma grid_mem_T (z : ℤ) (n : ℕ) : (z : ℝ) / 9 ^ n ∈ T := by
  induction n with
  | zero => simpa using int_mem_T z
  | succ n ih =>
    convert T_scale ih using 1
    rw [pow_succ, div_mul_eq_div_div]
    unfold q
    ring

private lemma floor_grid_tendsto (x : ℝ) :
    Tendsto (fun n : ℕ => (⌊(9 : ℝ) ^ n * x⌋ : ℝ) / (9 : ℝ) ^ n) atTop (𝓝 x) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one q_pos.le q_lt_one
  have hl : Tendsto (fun n : ℕ => x - q ^ n) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.sub hp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
  · intro n
    have hp₉ : 0 < (9 : ℝ) ^ n := by positivity
    apply (le_div_iff₀ hp₉).2
    change (x - (1 / 9 : ℝ) ^ n) * (9 : ℝ) ^ n ≤ (⌊(9 : ℝ) ^ n * x⌋ : ℝ)
    rw [div_pow, one_pow, sub_mul, div_mul_cancel₀ _ hp₉.ne']
    linarith only [Int.lt_floor_add_one ((9 : ℝ) ^ n * x)]
  · intro n
    exact (div_le_iff₀ (by positivity)).2 (by simpa [mul_comm] using Int.floor_le ((9 : ℝ) ^ n * x))

private lemma T_univ : T = univ := by
  apply eq_univ_of_forall
  intro x
  have hclosed : IsClosed T := Real.isClosed_range_intCast.add_left_of_isCompact A_compact
  exact hclosed.mem_of_tendsto (floor_grid_tendsto x)
    (Eventually.of_forall fun n => grid_mem_T ⌊(9 : ℝ) ^ n * x⌋ n)

private lemma K_interior_nonempty : (interior K).Nonempty := by
  let translate (z : ℤ) := (Homeomorph.subRight (z : ℝ)) ⁻¹' A
  have hclosed (z : ℤ) : IsClosed (translate z) :=
    A_compact.isClosed.preimage (Homeomorph.subRight (z : ℝ)).continuous
  have hcover : (⋃ z, translate z) = univ := by
    apply eq_univ_of_forall
    intro x
    have hx : x ∈ T := T_univ.symm ▸ mem_univ x
    obtain ⟨a, ha, _, ⟨z, rfl⟩, rfl⟩ := hx
    exact mem_iUnion.mpr ⟨z, by simpa [translate] using ha⟩
  obtain ⟨z, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  change x ∈ interior ((Homeomorph.subRight (z : ℝ)) ⁻¹' A) at hx
  rw [← Homeomorph.preimage_interior] at hx
  have ha : (interior A).Nonempty := ⟨x - (z : ℝ), hx⟩
  rw [A, interior_smul₀ q_pos.ne'] at ha
  obtain ⟨_, ⟨y, hy, _⟩⟩ := ha
  exact ⟨y, hy⟩

private def bit (b : Bool) : ℤ := if b then 1 else 0

private def signedBlock (a b : Bool × Bool) : ℤ :=
  15 * (bit a.1 - bit b.1) + 11 * (bit a.2 - bit b.2)

private lemma signedBlock_has_digit :
    ∀ a b : Bool × Bool, ∃ d : Fin 9, digit d = signedBlock a b := by
  decide

private lemma digit_has_bits : ∀ d : Fin 9, ∃ a b : Bool × Bool, digit d = signedBlock a b := by
  decide

private def selected (b : ℕ → Bool) (n : ℕ) : ℝ := if b n then terms n else 0

private lemma selected_eq (b : ℕ → Bool) (n : ℕ) :
    selected b n = (bit (b n) : ℝ) * terms n := by
  cases h : b n <;> simp [selected, bit, h]

private lemma selected_summable (b : ℕ → Bool) : Summable (selected b) := by
  apply terms_hasSum.summable.of_nonneg_of_le
  · intro n
    unfold selected
    split
    · exact (terms_pos n).le
    · exact le_rfl
  · intro n
    unfold selected
    split
    · exact le_rfl
    · exact (terms_pos n).le

private lemma mem_achievement_iff {y : ℝ} :
    y ∈ achievement terms ↔ ∃ b : ℕ → Bool, HasSum (selected b) y := by
  classical
  constructor
  · rintro ⟨s, hs⟩
    have he : s.indicator terms = selected s.boolIndicator := by
      funext n
      by_cases h : n ∈ s <;> simp [Set.boolIndicator, Set.indicator, selected, h]
    refine ⟨s.boolIndicator, he ▸ ?_⟩
    exact (hasSum_subtype_iff_indicator (s := s) (f := terms)).mp hs
  · rintro ⟨b, hb⟩
    let s : Set ℕ := {n | b n = true}
    have he : selected b = s.indicator terms := by
      funext n
      simp [s, Set.indicator, selected]
    exact ⟨s, (hasSum_subtype_iff_indicator (s := s) (f := terms)).mpr (he ▸ hb)⟩

private def blockBits (b : ℕ → Bool) (n : ℕ) : Bool × Bool := (b (2 * n), b (2 * n + 1))

private lemma selected_difference (a b : ℕ → Bool) (w : ℕ → Fin 9)
    (hw : ∀ n, digit (w n) = signedBlock (blockBits a n) (blockBits b n)) :
    (∑' n, selected a n) - (∑' n, selected b n) = (4 / 117 : ℝ) * expansion w := by
  let f (n : ℕ) := selected a n - selected b n
  have hf := (selected_summable a).sub (selected_summable b)
  have he : Summable (fun n => f (2 * n)) := hf.comp_injective (by intro i j h; change 2 * i = 2 * j at h; omega)
  have ho : Summable (fun n => f (2 * n + 1)) := hf.comp_injective (by intro i j h; change 2 * i + 1 = 2 * j + 1 at h; omega)
  rw [← (selected_summable a).tsum_sub (selected_summable b)]
  change (∑' n, f n) = _
  rw [(he.hasSum.even_add_odd ho.hasSum).tsum_eq, ← he.tsum_add ho, expansion, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [digitTerm, hw, signedBlock]
  push_cast
  simp only [f, selected_eq, blockBits, terms_even, terms_odd, pow_succ]
  unfold q
  ring

private def unpairBits (b : ℕ → Bool × Bool) (n : ℕ) : Bool :=
  if n % 2 = 0 then (b (n / 2)).1 else (b (n / 2)).2

private lemma blockBits_unpair (b : ℕ → Bool × Bool) (n : ℕ) :
    blockBits (unpairBits b) n = b n := by
  have h₁ : 2 * n / 2 = n := by omega
  have h₂ : (2 * n + 1) / 2 = n := by omega
  have h₃ : 2 * n % 2 = 0 := by omega
  have h₄ : (2 * n + 1) % 2 = 1 := by omega
  simp [blockBits, unpairBits, h₁, h₂, h₃, h₄]

private def scale : ℝ := 4 / 117

private lemma scale_pos : 0 < scale := by norm_num [scale]

private lemma difference_eq : achievement terms - achievement terms = scale • K := by
  ext x
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    obtain ⟨a, ha⟩ := mem_achievement_iff.mp hu
    obtain ⟨b, hb⟩ := mem_achievement_iff.mp hv
    choose w hw using fun n => signedBlock_has_digit (blockBits a n) (blockBits b n)
    refine mem_smul_set.mpr ⟨expansion w, mem_range_self w, ?_⟩
    exact (ha.tsum_eq ▸ hb.tsum_eq ▸ selected_difference a b w hw).symm
  · intro hx
    obtain ⟨_, ⟨w, rfl⟩, rfl⟩ := mem_smul_set.mp hx
    choose a b hw using fun n => digit_has_bits (w n)
    let u := unpairBits a
    let v := unpairBits b
    refine ⟨∑' n, selected u n, mem_achievement_iff.mpr ⟨u, (selected_summable u).hasSum⟩,
      ∑' n, selected v n, mem_achievement_iff.mpr ⟨v, (selected_summable v).hasSum⟩, ?_⟩
    exact selected_difference u v w (fun n => by simpa [u, v, blockBits_unpair] using hw n)

private lemma first_digit_zero {x : ℝ} (hx : x ∈ K) (hsmall : |x| < 3 / 4) : 9 * x ∈ K := by
  obtain ⟨w, rfl⟩ := hx
  let y := expansion (fun n => w (n + 1))
  have hy : y ∈ K := mem_range_self _
  have hhead : expansion w = (digit (w 0) : ℝ) + q * y := expansion_head w
  have habsy := abs_le.mp (K_bound hy)
  have habsx := abs_lt.mp hsmall
  have hd : digit (w 0) = 0 := by
    have hcases : ∀ d : Fin 9, digit d = 0 ∨ digit d ≤ -4 ∨ 4 ≤ digit d := by decide
    rcases hcases (w 0) with hz | hneg | hpos
    · exact hz
    · have hneg' : (digit (w 0) : ℝ) ≤ -4 := by exact_mod_cast hneg
      unfold q at hhead
      linarith [habsy.1, habsx.1]
    · have hpos' : 4 ≤ (digit (w 0) : ℝ) := by exact_mod_cast hpos
      unfold q at hhead
      linarith [habsy.2, habsx.2]
  rw [hd] at hhead
  convert hy using 1
  rw [hhead]
  norm_num [q]
  ring

private lemma gap_at_every_scale (hprefix : ∀ d e : Fin 9,
    9 * digit d + digit e ≤ 40 ∨ 47 ≤ 9 * digit d + digit e) {x : ℝ}
    (hx : x ∈ Ioo (173 / 36 : ℝ) (175 / 36)) (n : ℕ) : x * q ^ n ∉ K := by
  induction n with
  | zero =>
    simp only [pow_zero, mul_one]
    rintro ⟨w, rfl⟩
    let y := expansion (fun j => w (j + 1 + 1))
    have hy : y ∈ K := mem_range_self _
    have h₁ := expansion_head w
    have h₂ := expansion_head (fun j => w (j + 1))
    change expansion (fun j => w (j + 1)) = (digit (w 1) : ℝ) + q * y at h₂
    rw [h₂] at h₁
    unfold q at h₁
    have hb := abs_le.mp (K_bound hy)
    obtain ⟨hl, hu⟩ := hx
    rcases hprefix (w 0) (w 1) with h | h
    · have hc : 9 * (digit (w 0) : ℝ) + (digit (w 1) : ℝ) ≤ 40 := by exact_mod_cast h
      linarith only [hc, hb.2, hl, h₁]
    · have hc : 47 ≤ 9 * (digit (w 0) : ℝ) + (digit (w 1) : ℝ) := by exact_mod_cast h
      linarith only [hc, hb.1, hu, h₁]
  | succ n ih =>
    intro hm
    have hxpos : 0 < x := lt_trans (by norm_num) hx.1
    have hb : x * q ^ n ≤ x := mul_le_of_le_one_right hxpos.le (pow_le_one₀ q_pos.le q_lt_one.le)
    have hsmall : |x * q ^ (n + 1)| < 3 / 4 := by
      rw [abs_of_pos (mul_pos hxpos (pow_pos q_pos _)), pow_succ, ← mul_assoc]
      have hq : q = (1 / 9 : ℝ) := rfl
      conv_lhs => arg 2; rw [hq]
      linarith only [hb, hx.2]
    apply ih
    convert first_digit_zero hm hsmall using 1
    rw [pow_succ]
    unfold q
    ring

private lemma included (n : ℕ) : 4 * q ^ n ∈ K := by
  induction n with
  | zero =>
    simpa [digit] using prepend_mem (4 : Fin 9) zero_mem_K
  | succ n ih =>
    convert prepend_mem (0 : Fin 9) ih using 1
    simp [digit, pow_succ]
    ring

private lemma zero_not_interior (hgap : ∀ n : ℕ, (29 / 6 : ℝ) * q ^ n ∉ K) :
    (0 : ℝ) ∉ interior K := by
  intro h
  have ht : Tendsto (fun n : ℕ => (29 / 6 : ℝ) * q ^ n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one q_pos.le q_lt_one)
  obtain ⟨n, hn⟩ := (ht.eventually (mem_interior_iff_mem_nhds.mp h)).exists
  exact hgap n hn

private lemma no_finite_intervals (hgap : ∀ n : ℕ, (29 / 6 : ℝ) * q ^ n ∉ K) :
    ¬ finiteIntervals (scale • K) := by
  classical
  rintro ⟨m, pieces, hconnected, hcover⟩
  have hin (n : ℕ) : scale * (4 * q ^ n) ∈ ⋃ i, pieces i := by
    rw [← hcover]
    exact mem_smul_set.mpr ⟨_, included n, rfl⟩
  choose piece hp using fun n => mem_iUnion.mp (hin n)
  obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite piece
  wlog hij : i < j generalizing i j
  · exact this j i hne.symm heq.symm (by omega)
  have hsmall : scale * (4 * q ^ j) ≤ scale * ((29 / 6) * q ^ (i + 1)) := by
    apply mul_le_mul_of_nonneg_left _ scale_pos.le
    have hp' : q ^ j ≤ q ^ (i + 1) := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with h | h
      · rw [← h]
      · exact (pow_lt_pow_right_of_lt_one₀ q_pos q_lt_one h).le
    linarith [pow_pos q_pos (i + 1)]
  have hlarge : scale * ((29 / 6) * q ^ (i + 1)) ≤ scale * (4 * q ^ i) := by
    apply mul_le_mul_of_nonneg_left _ scale_pos.le
    rw [pow_succ, ← mul_assoc]
    have hcoeff : (29 / 6 : ℝ) * q ≤ 4 := by norm_num [q]
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hcoeff (pow_nonneg q_pos.le _)
  have hmiddle := (hconnected (piece j)).out (hp j) (heq ▸ hp i) ⟨hsmall, hlarge⟩
  have hmem : scale * ((29 / 6) * q ^ (i + 1)) ∈ scale • K := by
    rw [hcover]
    exact mem_iUnion.mpr ⟨piece j, hmiddle⟩
  obtain ⟨y, hy, hy_eq⟩ := mem_smul_set.mp hmem
  change scale * y = scale * ((29 / 6) * q ^ (i + 1)) at hy_eq
  exact hgap (i + 1) (mul_left_cancel₀ scale_pos.ne' hy_eq ▸ hy)

/-- The normalized two-term blocks give a counterexample to Question 5.1. -/
theorem result : ¬ claim := by
  intro h
  have hprefix : ∀ d e : Fin 9, 9 * digit d + digit e ≤ 40 ∨ 47 ≤ 9 * digit d + digit e := by
    decide
  have hgap (n : ℕ) : (29 / 6 : ℝ) * q ^ n ∉ K :=
    gap_at_every_scale hprefix (by constructor <;> norm_num) n
  have hnonempty : (interior (achievement terms - achievement terms)).Nonempty := by
    rw [difference_eq, interior_smul₀ scale_pos.ne']
    exact K_interior_nonempty.smul_set
  have hnotfinite : ¬ finiteIntervals (achievement terms - achievement terms) := by
    rw [difference_eq]
    exact no_finite_intervals hgap
  have hz := h terms terms_pos terms_hasSum.summable terms_hasSum.tsum_eq
    (fun n => (terms_fast_and_smallGap n).1) hnonempty hnotfinite
    ⟨0, fun n _ => (terms_fast_and_smallGap n).2⟩
  rw [difference_eq, interior_smul₀ scale_pos.ne'] at hz
  obtain ⟨y, hy, hy_eq⟩ := mem_smul_set.mp hz
  change scale * y = 0 at hy_eq
  exact zero_not_interior hgap ((mul_eq_zero.mp hy_eq).resolve_left scale_pos.ne' ▸ hy)

end
end D5.S3.Topology.Measures.MarchwickiCentreGap
