/- GID: D5/S3/Topology/Measures/MarchwickiPeriodicThree
   generality: I
   mirror-B: D5/B/S3/Topology/Measures/MarchwickiPeriodicThree
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Topology/Measures/MarchwickiPeriodicThree.claim; result=D5/S3/Topology/Measures/MarchwickiPeriodicThree.result; claim=D5/S3/Topology/Measures/MarchwickiPeriodicThree.claim
   digest: The periodic block (156, 47, 16) gives a centre interval in 3C and centre gaps in 4C. -/

module

import all D5.S3.Topology.Measures.MarchwickiOddCentre.DigitSeries
import all D5.S3.Topology.Measures.MarchwickiOddCentre
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# The multigeometric clause of Marchwicki's Question 4.8

The whole exponent-one block with weights 156, 47, 16 and ratio 1/64 is
normalized by 21/73. Its threefold achievement-set sum has a centre interval.
The fourfold sum has gaps accumulating at its centre.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter
open scoped Pointwise Topology

namespace D5.S3.Topology.Measures.MarchwickiPeriodicThree

open D5.S3.Topology.Measures.MarchwickiOddCentre hiding claim result

noncomputable section

/-- The implication in the second clause of Question 4.8, for normalized positive
fast-convergent multigeometric series with any nonempty integer weight block. -/
public def claim : Prop :=
  ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Summable a → (∑' n, a n) = 1 →
    (∀ n, tail a n < a n) →
    (∃ l : ℕ, 0 < l ∧ ∃ (k : Fin l → ℤ) (r c : ℝ),
      (∀ i, 0 < k i) ∧ 0 < r ∧ r < 1 ∧ 0 < c ∧
      ∀ (n : ℕ) (i : Fin l), a (l * n + i.val) = c * (k i : ℝ) * r ^ (n + 1)) →
    let C := achievement a
    (3 / 2 : ℝ) ∈ interior (minkowski 3 C) → (2 : ℝ) ∈ interior (minkowski 4 C)

private def q : ℝ := 1 / 64

private def scale : ℝ := 21 / 73

private def weights : Fin 3 → ℤ := ![156, 47, 16]

private lemma q_pos : 0 < q := by norm_num [q]

private lemma q_lt_one : q < 1 := by norm_num [q]

private lemma scale_pos : 0 < scale := by norm_num [scale]

private lemma weights_pos (i : Fin 3) : 0 < weights i := by
  fin_cases i <;> decide

private def terms : ℕ → ℝ :=
  blockTerm q (fun i => (scale * q) * (weights i : ℝ))

private lemma terms_at (n : ℕ) (i : Fin 3) :
    terms (3 * n + i.val) = scale * (weights i : ℝ) * q ^ (n + 1) := by
  rw [terms, blockTerm_at, pow_succ]
  ring

private lemma terms_pos (n : ℕ) : 0 < terms n := by
  exact mul_pos (mul_pos (mul_pos scale_pos q_pos) (by exact_mod_cast weights_pos _))
    (pow_pos q_pos _)

private lemma scaled_weight_sum : (∑ i, (scale * q) * (weights i : ℝ)) = (1 - q) := by
  norm_num [Fin.sum_univ_three, weights, scale, q]

private lemma terms_hasSum : HasSum terms 1 := by
  simpa only [terms, scaled_weight_sum, div_self (sub_ne_zero.mpr q_lt_one.ne')] using
    blockTerm_hasSum q_pos.le q_lt_one (fun i => (scale * q) * (weights i : ℝ))

private lemma terms_fast (j : ℕ) : tail terms j < terms j := by
  obtain ⟨⟨n, i⟩, rfl⟩ := (Nat.divModEquiv 3).symm.surjective j
  change tail terms (n * 3 + i.val) < terms (n * 3 + i.val)
  rw [Nat.mul_comm n 3]
  have htail : tail terms (3 * n + 2) = q ^ (n + 1) := by
    rw [terms, blockTail_last q_pos.le q_lt_one, scaled_weight_sum,
      div_self (sub_ne_zero.mpr q_lt_one.ne'), mul_one]
  have h₀ : terms (3 * n + 0) = scale * 156 * q ^ (n + 1) := terms_at n 0
  have h₁ : terms (3 * n + 1) = scale * 47 * q ^ (n + 1) := terms_at n 1
  have h₂ : terms (3 * n + 2) = scale * 16 * q ^ (n + 1) := terms_at n 2
  have hpow := pow_pos q_pos (n + 1)
  have hs := terms_hasSum.summable
  fin_cases i
  · change tail terms (3 * n + 0) < terms (3 * n + 0)
    rw [tail_step hs (3 * n + 0), tail_step hs (3 * n + 1), htail, h₀, h₁, h₂]
    norm_num [scale]
    linarith only [hpow]
  · change tail terms (3 * n + 1) < terms (3 * n + 1)
    rw [tail_step hs (3 * n + 1), htail, h₁, h₂]
    norm_num [scale]
    linarith only [hpow]
  · change tail terms (3 * n + 2) < terms (3 * n + 2)
    rw [htail, h₂]
    norm_num [scale]
    linarith only [hpow]

private def blockChoices (m : ℕ) : List (Fin 3 → Fin (m + 1)) :=
  (List.finRange (m + 1)).flatMap fun a =>
    (List.finRange (m + 1)).flatMap fun b =>
      (List.finRange (m + 1)).map fun c => ![a, b, c]

private lemma mem_blockChoices {m : ℕ} (d : Fin 3 → Fin (m + 1)) :
    d ∈ blockChoices m := by
  have hd : ![d 0, d 1, d 2] = d := by
    funext i
    fin_cases i <;> rfl
  rw [← hd]
  simp [blockChoices]

private def digits (m : ℕ) : List ℤ := (blockChoices m).map (blockDigit weights)

private lemma mem_digits {m : ℕ} (d : Fin 3 → Fin (m + 1)) :
    blockDigit weights d ∈ digits m :=
  List.mem_map.mpr ⟨d, mem_blockChoices d, rfl⟩

private lemma digit3_bounds (d : Fin 3 → Fin 4) :
    0 ≤ (blockDigit weights d : ℝ) ∧ |(blockDigit weights d : ℝ)| ≤ 657 := by
  have h : ∀ z ∈ digits 3, 0 ≤ z ∧ |z| ≤ 657 := by decide
  exact_mod_cast h _ (mem_digits d)

private lemma digit3_residue (z : ℤ) :
    ∃ (d : Fin 3 → Fin 4) (k : ℤ), z = blockDigit weights d + 64 * k := by
  have h : ∀ r : Fin 64, (r.val : ℤ) ∈ (digits 3).map (· % 64) := by decide
  have hz₀ := Int.emod_nonneg z (by decide : (64 : ℤ) ≠ 0)
  have hz₁ := Int.emod_lt_of_pos z (by decide : (0 : ℤ) < 64)
  let r : Fin 64 := ⟨(z % 64).toNat, by omega⟩
  have hr : (r.val : ℤ) = z % 64 := Int.toNat_of_nonneg hz₀
  obtain ⟨_, hd, he⟩ := List.mem_map.mp (h r)
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hd
  refine ⟨d, z / 64 - blockDigit weights d / 64, ?_⟩
  rw [hr] at he
  omega

private def K : Set ℝ := q • digitSet q (blockDigit (m := 3) weights)

private lemma K_compact : IsCompact K := by
  let α := Fin 3 → Fin 4
  let : TopologicalSpace α := ⊥
  let : DiscreteTopology α := ⟨rfl⟩
  exact (digitSet_compact (α := α) q_pos.le q_lt_one (fun d => (digit3_bounds d).2)).smul q

private lemma K_bounds {x : ℝ} (hx : x ∈ K) : x ∈ Icc 0 (73 / 7) := by
  obtain ⟨_, ⟨w, rfl⟩, rfl⟩ := mem_smul_set.mp hx
  change 0 ≤ q * expansion q (blockDigit weights) w ∧
    q * expansion q (blockDigit weights) w ≤ 73 / 7
  refine ⟨mul_nonneg q_pos.le (expansion_nonneg q_pos.le (fun d => (digit3_bounds d).1) w), ?_⟩
  have hb := (abs_le.mp (expansion_bound q_pos.le q_lt_one (fun d => (digit3_bounds d).2) w)).2
  calc
    _ ≤ q * (657 / (1 - q)) := mul_le_mul_of_nonneg_left hb q_pos.le
    _ = _ := by norm_num [q]

private lemma K_prefix (d : Fin 3 → Fin 4) {x : ℝ} (hx : x ∈ K) :
    q * ((blockDigit weights d : ℝ) + x) ∈ K := by
  obtain ⟨y, hy, rfl⟩ := mem_smul_set.mp hx
  exact mem_smul_set.mpr ⟨_, prepend_mem q_pos.le q_lt_one (fun e => (digit3_bounds e).2) d hy, rfl⟩

private lemma K_suffix {x : ℝ} (hx : x ∈ K) :
    ∃ d : Fin 3 → Fin 4, 64 * x - (blockDigit weights d : ℝ) ∈ K := by
  obtain ⟨_, ⟨w, rfl⟩, rfl⟩ := mem_smul_set.mp hx
  refine ⟨w 0, mem_smul_set.mpr ⟨_, ⟨fun j => w (j + 1), rfl⟩, ?_⟩⟩
  change q * expansion q (blockDigit weights) (fun j => w (j + 1)) =
    64 * (q * expansion q (blockDigit weights) w) - (blockDigit weights (w 0) : ℝ)
  rw [expansion_head q_pos.le q_lt_one (fun e => (digit3_bounds e).2) w]
  dsimp [q]
  ring

private lemma K_int_cover (x : ℝ) : x ∈ K + range ((↑) : ℤ → ℝ) := by
  let T := K + range ((↑) : ℤ → ℝ)
  have hzero : (0 : ℝ) ∈ K := by
    refine mem_smul_set.mpr ⟨0, ⟨fun _ _ => 0, ?_⟩, smul_zero _⟩
    simp [expansion, digitTerm, blockDigit]
  have hint (z : ℤ) : (z : ℝ) ∈ T := ⟨0, hzero, z, mem_range_self z, zero_add _⟩
  have hscale {u : ℝ} (hu : u ∈ T) : q * u ∈ T := by
    obtain ⟨a, ha, _, ⟨z, rfl⟩, rfl⟩ := hu
    obtain ⟨d, k, hk⟩ := digit3_residue z
    refine ⟨_, K_prefix d ha, k, mem_range_self k, ?_⟩
    have hk' : (z : ℝ) = (blockDigit weights d : ℝ) + 64 * (k : ℝ) := by exact_mod_cast hk
    rw [hk']
    dsimp [q]
    ring
  have hgrid (z : ℤ) (n : ℕ) : (z : ℝ) / 64 ^ n ∈ T := by
    induction n with
    | zero => simpa using hint z
    | succ n ih =>
      convert hscale ih using 1
      rw [pow_succ, div_mul_eq_div_div]
      dsimp [q]
      ring
  have hclosed : IsClosed T := Real.isClosed_range_intCast.add_left_of_isCompact K_compact
  apply hclosed.mem_of_tendsto (floor_grid_tendsto (N := 64) (by norm_num) x)
  exact Eventually.of_forall fun n => by exact_mod_cast hgrid ⌊(64 : ℝ) ^ n * x⌋ n

/-- Advance all numerators, in units of 1/14, whose remainders stay in the hull. -/
private def follow (states : List ℤ) : List ℤ :=
  ((states.flatMap fun n => (digits 3).map fun d => 64 * n - 14 * d).filter
    fun n => 0 ≤ n && n ≤ 146).eraseDups

private lemma survives {states : List ℤ} {n : ℤ} (hn : n ∈ states)
    (hx : (n : ℝ) / 14 ∈ K) :
    ∃ m ∈ follow states, (m : ℝ) / 14 ∈ K := by
  obtain ⟨d, hd⟩ := K_suffix hx
  let m : ℤ := 64 * n - 14 * blockDigit weights d
  have hm : (m : ℝ) / 14 ∈ K := by
    convert hd using 1
    simp only [m, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    ring
  have hb := K_bounds hm
  have hlo : 0 ≤ (m : ℝ) := by linarith only [hb.1]
  have hhi : (m : ℝ) ≤ 146 := by linarith only [hb.2]
  refine ⟨m, ?_, hm⟩
  simp only [follow, List.mem_eraseDups, List.mem_filter, List.mem_flatMap, List.mem_map,
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨n, hn, _, mem_digits d, rfl⟩, by exact_mod_cast hlo, by exact_mod_cast hhi⟩

private def competing : List ℤ := [3, 17, 31, 45, 59, 87, 101, 115, 129, 143]

private lemma no_competing_translate (z : ℤ) (hz : z ≠ 0) :
    (73 / 14 : ℝ) - z ∉ K := by
  intro hx
  let n : ℤ := 73 - 14 * z
  have hn : (n : ℝ) / 14 ∈ K := by
    convert hx using 1
    simp only [n, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    ring
  have hb := K_bounds hn
  have hlo : (0 : ℤ) ≤ n := by exact_mod_cast (show 0 ≤ (n : ℝ) by linarith only [hb.1])
  have hhi : n ≤ 146 := by exact_mod_cast (show (n : ℝ) ≤ 146 by linarith only [hb.2])
  have hstart : n ∈ competing := by
    simp only [competing, List.mem_cons, List.not_mem_nil, or_false]
    dsimp [n] at *
    omega
  obtain ⟨n₁, hn₁, hx₁⟩ := survives hstart hn
  obtain ⟨n₂, hn₂, hx₂⟩ := survives hn₁ hx₁
  obtain ⟨n₃, hn₃, hx₃⟩ := survives hn₂ hx₂
  obtain ⟨n₄, hn₄, _⟩ := survives hn₃ hx₃
  have hempty : follow (follow (follow (follow competing))) = [] := by decide
  rw [hempty] at hn₄
  exact List.not_mem_nil hn₄

private lemma K_centre : (73 / 14 : ℝ) ∈ interior K := by
  let Z := range ((↑) : ℤ → ℝ) ∩ (Iic (-1 : ℝ) ∪ Ici 1)
  have hZ : IsClosed Z := Real.isClosed_range_intCast.inter (isClosed_Iic.union isClosed_Ici)
  have hclosed : IsClosed (K + Z) := hZ.add_left_of_isCompact K_compact
  have hsubset : (K + Z)ᶜ ⊆ K := by
    intro x hx
    obtain ⟨a, ha, _, ⟨z, rfl⟩, rfl⟩ := K_int_cover x
    by_cases hz : z = 0
    · simpa [hz] using ha
    · exfalso
      apply hx
      refine ⟨a, ha, (z : ℝ), ⟨mem_range_self z, ?_⟩, rfl⟩
      have h : z ≤ -1 ∨ 1 ≤ z := by omega
      rcases h with h | h
      · exact Or.inl (mem_Iic.mpr (by exact_mod_cast h))
      · exact Or.inr (mem_Ici.mpr (by exact_mod_cast h))
  have hcentre : (73 / 14 : ℝ) ∈ (K + Z)ᶜ := by
    rintro ⟨a, ha, _, ⟨⟨z, rfl⟩, hz⟩, he⟩
    change (z : ℝ) ≤ -1 ∨ 1 ≤ (z : ℝ) at hz
    have hne : z ≠ 0 := by
      intro h
      have hz' : (0 : ℝ) ≤ -1 ∨ 1 ≤ (0 : ℝ) := by simpa only [h, Int.cast_zero] using hz
      norm_num at hz'
    apply no_competing_translate z hne
    rwa [← he, add_sub_cancel_right]
  exact interior_maximal hsubset hclosed.isOpen_compl hcentre

private lemma three_centre : (3 / 2 : ℝ) ∈ interior (minkowski 3 (achievement terms)) := by
  have heq : minkowski 3 (achievement terms) = scale • K := by
    ext x
    rw [terms, block_minkowski q_pos.le q_lt_one (mul_nonneg scale_pos.le q_pos.le) weights
      (fun i => (weights_pos i).le) 3]
    constructor
    · rintro ⟨w, rfl⟩
      exact mem_smul_set.mpr ⟨_, mem_smul_set.mpr ⟨_, ⟨w, rfl⟩, rfl⟩,
        (mul_assoc _ _ _).symm⟩
    · rintro ⟨_, ⟨_, ⟨w, rfl⟩, rfl⟩, rfl⟩
      exact ⟨w, mul_assoc _ _ _⟩
  rw [heq, interior_smul₀ scale_pos.ne']
  refine mem_smul_set.mpr ⟨73 / 14, K_centre, ?_⟩
  change scale * (73 / 14) = 3 / 2
  norm_num [scale]

private def signedDigit (d : Fin 3 → Fin 5) : ℤ := blockDigit weights d - 438

set_option maxRecDepth 1024 in
private lemma signed_bounds (d : Fin 3 → Fin 5) :
    |signedDigit d| ≤ 438 ∧ (signedDigit d = 438 ∨ signedDigit d ≤ 422) ∧
      (signedDigit d = 0 ∨ 15 ≤ |signedDigit d|) := by
  have h : ∀ z ∈ digits 4, |z - 438| ≤ 438 ∧ (z - 438 = 438 ∨ z - 438 ≤ 422) ∧
      (z - 438 = 0 ∨ 15 ≤ |z - 438|) := by decide
  exact h _ (mem_digits d)

private lemma signed_expansion (w : ℕ → Fin 3 → Fin 5) :
    expansion q signedDigit w = expansion q (blockDigit weights) w - 438 / (1 - q) := by
  have hgeo := (hasSum_geometric_of_lt_one q_pos.le q_lt_one).mul_left (438 : ℝ)
  have hbound (d : Fin 3 → Fin 5) : |(blockDigit weights d : ℝ)| ≤ 876 := by
    have h : |(signedDigit d : ℝ)| ≤ 438 := by exact_mod_cast (signed_bounds d).1
    rw [abs_le] at h ⊢
    simp only [signedDigit, Int.cast_sub, Int.cast_ofNat] at h
    constructor <;> linarith only [h.1, h.2]
  unfold expansion
  rw [show 438 / (1 - q) = _ from (hgeo.tsum_eq.trans (div_eq_mul_inv _ _).symm).symm,
    ← (digitTerm_summable q_pos.le q_lt_one hbound w).tsum_sub hgeo.summable]
  apply tsum_congr
  intro n
  simp only [digitTerm, signedDigit, Int.cast_sub, Int.cast_ofNat]
  ring

private lemma four_centre : (2 : ℝ) ∉ interior (minkowski 4 (achievement terms)) := by
  have hgap (n : ℕ) : (438 - 15 / 2 : ℝ) * q ^ n ∉ digitSet q signedDigit :=
    digitSet_gap q_pos q_lt_one (by norm_num)
      (fun d => by exact_mod_cast (signed_bounds d).1) (by norm_num [q])
      (fun d => by
        have hd : (signedDigit d : ℝ) = 438 ∨ (signedDigit d : ℝ) ≤ 422 := by
          exact_mod_cast (signed_bounds d).2.1
        exact hd.imp id (fun h => h.trans (by norm_num)))
      (fun d => by exact_mod_cast (signed_bounds d).2.2) (by norm_num) n
  let y (n : ℕ) := (2 : ℝ) + (scale * q) * ((438 - 15 / 2) * q ^ n)
  have hlim : Tendsto y atTop (𝓝 2) := by
    simpa [y] using tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one q_pos.le q_lt_one)))
  intro h
  obtain ⟨n, hn⟩ := (hlim.eventually_mem (mem_interior_iff_mem_nhds.mp h)).exists
  obtain ⟨w, hw⟩ := (block_minkowski q_pos.le q_lt_one (mul_nonneg scale_pos.le q_pos.le)
    weights (fun i => (weights_pos i).le) 4).mp hn
  apply hgap n
  refine ⟨w, ?_⟩
  apply mul_left_cancel₀ (mul_pos scale_pos q_pos).ne'
  change (scale * q) * expansion q signedDigit w = _
  rw [signed_expansion, mul_sub, hw]
  have hnorm : (scale * q) * (438 / (1 - q)) = 2 := by norm_num [scale, q]
  rw [hnorm]
  dsimp only [y]
  ring

private theorem counterexample :
    let k : Fin 3 → ℤ := ![156, 47, 16]
    let r : ℝ := 1 / 64
    let c : ℝ := 21 / 73
    0 < r ∧ r < 1 ∧ 0 < c ∧ (∀ i, 0 < k i) ∧
      (∀ (n : ℕ) (i : Fin 3), terms (3 * n + i.val) = c * (k i : ℝ) * r ^ (n + 1)) ∧
      (∀ n, 0 < terms n) ∧ HasSum terms 1 ∧ (∀ n, tail terms n < terms n) ∧
      let C := achievement terms
      (3 / 2 : ℝ) ∈ interior (minkowski 3 C) ∧ (2 : ℝ) ∉ interior (minkowski 4 C) :=
  ⟨q_pos, q_lt_one, scale_pos, weights_pos, terms_at, terms_pos, terms_hasSum, terms_fast,
    three_centre, four_centre⟩

/-- The normalized multigeometric implication from the third to the fourth power is false. -/
public theorem result : ¬ claim := by
  intro h
  obtain ⟨hr, hr', hc, hk, hblock, hpos, hsum, hfast, h3, h4⟩ := counterexample
  exact h4 (h terms hpos hsum.summable hsum.tsum_eq hfast
    ⟨3, by decide, weights, q, scale, hk, hr, hr', hc, hblock⟩ h3)

end
end D5.S3.Topology.Measures.MarchwickiPeriodicThree
