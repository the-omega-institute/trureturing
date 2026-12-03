/- GID: D5/S1/Recurrence/SlowRecurrence/CriticalSet
   generality: G
   mirror-B: D5/B/S1/Recurrence/SlowRecurrence/CriticalSet
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [lit/aliabadi2026slowrecurrences]
   utility: none
   digest: Logarithmic asymptotics for Aliabadi’s full critical set. -/

import D5.S1.Recurrence.SlowRecurrence.SeedClasses
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Filter Asymptotics
open scoped BigOperators Classical

namespace AliabadiQ62

/-- The distinct positive integers in a set that are at most the real cutoff. -/
noncomputable def window (S : Set ℕ) (x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ S)

private theorem mem_window {S : Set ℕ} {x : ℝ} {n : ℕ} :
    n ∈ window S x ↔ 1 ≤ n ∧ (n : ℝ) ≤ x ∧ n ∈ S := by
  classical
  rw [window, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hn, hx⟩, hs⟩
    exact ⟨hn, (Nat.le_floor_iff' (by omega)).mp hx, hs⟩
  · rintro ⟨hn, hx, hs⟩
    exact ⟨⟨hn, Nat.le_floor hx⟩, hs⟩

private theorem expBounds {f : ℕ → ℕ} {B A E : ℝ}
    (hB : 1 < B) (hA : 0 < A)
    (h : ∀ᶠ k in atTop, |(f k : ℝ) - A * B ^ k| ≤ E) :
    ∀ᶠ k in atTop, A / 2 * B ^ k ≤ (f k : ℝ) ∧ (f k : ℝ) ≤ 2 * A * B ^ k := by
  filter_upwards [h, (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hB)) (2 * E / A)]
    with k hk hlarge
  have hmul := (div_le_iff₀ hA).mp hlarge
  have hb : 0 ≤ A * B ^ k := by positivity
  have habs := abs_le.mp hk
  constructor <;> linarith

private theorem exponential_flip {B C x : ℝ} {k : ℕ}
    (hB : 1 < B) (hC : 0 < C) (hx : 0 < x) :
    C * B ^ k ≤ x ↔ (k : ℝ) ≤ (Real.log x - Real.log C) / Real.log B := by
  have hpow : 0 < B ^ k := pow_pos (by linarith) _
  rw [le_div_iff₀ (Real.log_pos hB), ← (Real.log_le_log_iff (mul_pos hC hpow) hx),
    Real.log_mul hC.ne' hpow.ne', Real.log_pow]
  constructor <;> intro h <;> linarith

/-- An integer sequence of exponential growth with bounded error contributes one
value per unit of logarithm in its growth base. Its tail is strictly increasing. -/
private theorem range_count_isBigO {f : ℕ → ℕ} {B A E : ℝ}
    (hB : 1 < B) (hA : 0 < A)
    (h : ∀ᶠ k in atTop, |(f k : ℝ) - A * B ^ k| ≤ E) :
    (fun x => ((window (Set.range f) x).card : ℝ) - Real.log x / Real.log B)
      =O[atTop] (fun _ => (1 : ℝ)) := by
  have hlog := Real.log_pos hB
  have hlow : 0 < A / 2 := by positivity
  have hupp : 0 < 2 * A := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (expBounds hB hA h)
  have hgap : 0 < A * (B - 1) := mul_pos hA (sub_pos.mpr hB)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h.and
    (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hB) ((2 * E + 1) / (A * (B - 1)))))
  let T := max N N₀
  have hinj : Set.InjOn f (Set.Ici T) := by
    apply StrictMonoOn.injOn
    intro k hk l hl hkl
    have hkn := hN₀ k ((le_max_right N N₀).trans hk)
    have hln := hN₀ l ((le_max_right N N₀).trans hl)
    have hsep := (div_le_iff₀ hgap).mp hkn.2
    have hstep : B ^ (k + 1) ≤ B ^ l := pow_le_pow_right₀ hB.le (by omega)
    have hordered := mul_le_mul_of_nonneg_left hstep hA.le
    have hnext : A * B ^ (k + 1) = A * B ^ k + B ^ k * (A * (B - 1)) := by
      rw [pow_succ]
      ring
    rw [hnext] at hordered
    have hf : (f k : ℝ) < (f l : ℝ) := by
      linarith [(abs_le.mp hkn.1).2, (abs_le.mp hln.1).1]
    exact_mod_cast hf
  have ht (k : ℕ) (hk : T ≤ k) := hN k ((le_max_left _ _).trans hk)
  refine (isBigO_one_iff ℝ).2 ⟨(T : ℝ) + 1 + |Real.log (A / 2) / Real.log B| +
    |Real.log (2 * A) / Real.log B|, ?_⟩
  change ∀ᶠ x : ℝ in atTop, ‖((window (Set.range f) x).card : ℝ) -
    Real.log x / Real.log B‖ ≤ _
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    tendsto_atTop.mp Real.tendsto_log_atTop (Real.log (A / 2)),
    tendsto_atTop.mp Real.tendsto_log_atTop (Real.log (2 * A))] with x hx hxlow hxupp
  have hxpos : 0 < x := by linarith
  let lo := (Real.log x - Real.log (2 * A)) / Real.log B
  let hi := (Real.log x - Real.log (A / 2)) / Real.log B
  have hhi : 0 ≤ hi := div_nonneg (sub_nonneg.mpr hxlow) hlog.le
  have lower : (Finset.Icc T ⌊lo⌋₊).card ≤ (window (Set.range f) x).card := by
    apply Finset.card_le_card_of_injOn f
    · intro k hk
      obtain ⟨hkT, hklo⟩ := Finset.mem_Icc.mp hk
      have hlo : 0 ≤ lo := div_nonneg (sub_nonneg.mpr hxupp) hlog.le
      have hkx := (exponential_flip hB hupp hxpos).mpr
        ((Nat.le_floor_iff hlo).mp hklo)
      have hpos : 0 < (f k : ℝ) :=
        (mul_pos hlow (pow_pos (by linarith) _)).trans_le (ht k hkT).1
      exact mem_window.mpr ⟨by exact_mod_cast hpos, (ht k hkT).2.trans hkx, ⟨k, rfl⟩⟩
    · intro k hk l hl hkl
      exact hinj (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hl).1 hkl
  have upper : (window (Set.range f) x).card ≤ T + (⌊hi⌋₊ + 1) := by
    calc
      _ ≤ (((Finset.range T).image f) ∪ ((Finset.range (⌊hi⌋₊ + 1)).image f)).card := by
        apply Finset.card_le_card
        intro n hn
        obtain ⟨_, hnx, k, rfl⟩ := mem_window.mp hn
        rw [Finset.mem_union]
        by_cases hk : k < T
        · exact Or.inl (Finset.mem_image_of_mem f (Finset.mem_range.mpr hk))
        · have hki := (exponential_flip hB hlow hxpos).mp
            ((ht k (le_of_not_gt hk)).1.trans hnx)
          have hkf := (Nat.le_floor_iff hhi).mpr hki
          exact Or.inr (Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega)))
      _ ≤ _ := (Finset.card_union_le _ _).trans (Nat.add_le_add
        (Finset.card_image_le.trans_eq (Finset.card_range _))
        (Finset.card_image_le.trans_eq (Finset.card_range _)))
  have hlo' : lo ≤ ((window (Set.range f) x).card : ℝ) + T := by
    rw [Nat.card_Icc] at lower
    have hle : ⌊lo⌋₊ + 1 ≤ (window (Set.range f) x).card + T := by omega
    have hc : (⌊lo⌋₊ : ℝ) + 1 ≤ ((window (Set.range f) x).card : ℝ) + T := by
      exact_mod_cast hle
    exact (Nat.lt_floor_add_one lo).le.trans hc
  have hhi' : ((window (Set.range f) x).card : ℝ) ≤ T + hi + 1 := by
    have hc : ((window (Set.range f) x).card : ℝ) ≤ T + ((⌊hi⌋₊ : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show (window (Set.range f) x).card ≤ T + ⌊hi⌋₊ + 1 by omega)
    linarith [Nat.floor_le hhi]
  dsimp [lo] at hlo'
  dsimp [hi] at hhi'
  rw [Real.norm_eq_abs, abs_le]
  rw [sub_div] at hlo' hhi'
  constructor <;> linarith [le_abs_self (Real.log (2 * A) / Real.log B),
    neg_abs_le (Real.log (A / 2) / Real.log B),
    abs_nonneg (Real.log (2 * A) / Real.log B), abs_nonneg (Real.log (A / 2) / Real.log B)]

/-- The union of the sequences whose labels belong to the finite set. -/
private def indexedValues {ι : Type*} (W : Finset ι) (f : ι → ℕ → ℕ) : Set ℕ :=
  {n | ∃ i ∈ W, ∃ k, f i k = n}

private theorem count_finite_change {S U : Set ℕ} (L : ℕ)
    (h : ∀ n > L, n ∈ S ↔ n ∈ U) :
    (fun x => ((window S x).card : ℝ) - (window U x).card)
      =O[atTop] (fun _ => (1 : ℝ)) := by
  classical
  have bound (A B : Set ℕ) (hab : ∀ n > L, n ∈ A → n ∈ B) (x : ℝ) :
      (window A x).card ≤ L + (window B x).card := by
    have hsub : window A x \ window B x ⊆ Finset.Icc 1 L := by
      intro n hn
      obtain ⟨ha, hb⟩ := Finset.mem_sdiff.mp hn
      obtain ⟨hpos, hx, hna⟩ := mem_window.mp ha
      apply Finset.mem_Icc.mpr
      exact ⟨hpos, le_of_not_gt (fun hgt => hb (mem_window.mpr ⟨hpos, hx, hab n hgt hna⟩))⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have := Finset.card_le_card_sdiff_add_card (s := window A x) (t := window B x)
    omega
  refine (isBigO_one_iff ℝ).2 ⟨(L : ℝ), ?_⟩
  change ∀ᶠ x : ℝ in atTop, ‖((window S x).card : ℝ) - (window U x).card‖ ≤ L
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, abs_le]
  have h₁ : ((window S x).card : ℝ) ≤ L + (window U x).card := by
    exact_mod_cast bound S U (fun n hn => (h n hn).mp) x
  have h₂ : ((window U x).card : ℝ) ≤ L + (window S x).card := by
    exact_mod_cast bound U S (fun n hn => (h n hn).mpr) x
  constructor <;> linarith

private theorem finite_family_count {ι : Type*} (W : Finset ι) (f : ι → ℕ → ℕ)
    (g : ℝ → ℝ)
    (hCount : ∀ i ∈ W, (fun x => ((window (Set.range (f i)) x).card : ℝ) - g x)
      =O[atTop] (fun _ => (1 : ℝ)))
    (hinj : Set.InjOn (fun p : ι × ℕ => f p.1 p.2) {p | p.1 ∈ W}) :
    (fun x => ((window (indexedValues W f) x).card : ℝ) - (W.card : ℝ) * g x)
      =O[atTop] (fun _ => (1 : ℝ)) := by
  classical
  have hunion (x : ℝ) :
      window (indexedValues W f) x = W.biUnion (fun i => window (Set.range (f i)) x) := by
    ext n
    simp only [mem_window, Finset.mem_biUnion, indexedValues, Set.mem_ofPred_eq, Set.mem_range]
    aesop
  have hdisj (x : ℝ) :
      (W : Set ι).PairwiseDisjoint (fun i => window (Set.range (f i)) x) := by
    intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro n hn hm
    obtain ⟨_, _, k, hk⟩ := mem_window.mp hn
    obtain ⟨_, _, l, hl⟩ := mem_window.mp hm
    exact hij (congrArg Prod.fst (hinj (x₁ := (i,k)) (x₂ := (j,l)) hi hj (hk.trans hl.symm)))
  refine (IsBigO.sum hCount).congr (fun x => ?_) (fun _ => rfl)
  rw [hunion, Finset.card_biUnion (hdisj x), Nat.cast_sum]
  simp only [Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]

/-- Transfer the logarithmic count from a finite family to a set that agrees
with the indexed values above a fixed threshold. -/
private theorem count_of_classification {ι : Type*} (W : Finset ι) (f : ι → ℕ → ℕ)
    (g : ℝ → ℝ)
    (hCount : ∀ i ∈ W, (fun x => ((window (Set.range (f i)) x).card : ℝ) - g x)
      =O[atTop] (fun _ => (1 : ℝ)))
    (hinj : Set.InjOn (fun p : ι × ℕ => f p.1 p.2) {p | p.1 ∈ W})
    {S : Set ℕ} (L : ℕ) (h : ∀ n > L, n ∈ S ↔ n ∈ indexedValues W f) :
    (fun x => ((window S x).card : ℝ) - (W.card : ℝ) * g x)
      =O[atTop] (fun _ => (1 : ℝ)) := by
  refine ((count_finite_change L h).add (finite_family_count W f g hCount hinj)).congr
    (fun x => ?_) (fun _ => rfl)
  ring

/-- A residue-class tail starts in block `start`. -/
private def blockIndex (start : ℕ) (r : Fin 4) (k : ℕ) : ℕ := 4 * (k + start) + r

/-- Each winning seed and residue contributes log x / (8 log m), up to a bounded error. -/
private theorem residue_count_isBigO {f : ℕ → ℕ} {m A E : ℝ}
    (hm : 1 < m) (hA : 0 < A) (start : ℕ) (r : Fin 4)
    (hgrowth : ∀ᶠ t in atTop, |(f t : ℝ) - A * m ^ (2 * t)| ≤ E) :
    (fun x => ((window (Set.range (fun k => f (blockIndex start r k))) x).card : ℝ) -
      Real.log x / (8 * Real.log m)) =O[atTop] (fun _ => (1 : ℝ)) := by
  have hm₀ : 0 < m := by linarith
  have hbase : 1 < m ^ 8 := one_lt_pow₀ hm (by decide)
  let shift := 2 * (4 * start + (r : ℕ))
  have hfit : ∀ᶠ k in atTop,
      |(f (blockIndex start r k) : ℝ) - (A * m ^ shift) * (m ^ 8) ^ k| ≤ E := by
    obtain ⟨T, hT⟩ := eventually_atTop.mp hgrowth
    refine eventually_atTop.mpr ⟨T, fun k hk => ?_⟩
    have hf := hT (blockIndex start r k) (by unfold blockIndex; omega)
    have hidx : 2 * blockIndex start r k = shift + 8 * k := by
      unfold blockIndex shift
      omega
    rwa [hidx, pow_add, pow_mul m 8 k, ← mul_assoc] at hf
  simpa only [Real.log_pow, Nat.cast_ofNat] using
    range_count_isBigO hbase (show 0 < A * m ^ shift by positivity) hfit

/-- The four integer multipliers in the stable winning criterion. -/
def residueMultiplier (m : ℤ) (r : Fin 4) : ℤ :=
  ![(m + 1) * (1 - m ^ 2), 1 - m ^ 2, m ^ 2 + 1, (m + 1) ^ 2] r

/-- The eventual winning criterion, including the equality case. -/
def wins (m : ℕ) (r : Fin 4) (c : ℕ) : Prop :=
  let z : ℤ := m
  z * (residueMultiplier z r * c % (z * (z ^ 2 + 1))) ≥ (c : ℤ) * (z + 1) ^ 2

local instance winsDecidable (m : ℕ) (r : Fin 4) (c : ℕ) : Decidable (wins m r c) := by
  unfold wins
  infer_instance

/-- The paper's seed sum (c=a+b) and first seed (a), tagged with the residue. -/
private abbrev SeedClass := Σ _ : Fin 4, Σ _ : ℕ, ℕ

/-- The number of winners in a stable index class. -/
def winnerWeight (m : ℕ) (r : Fin 4) : ℕ :=
  ∑ c ∈ Finset.Icc 2 (m ^ 2 + 1), if wins m r c then c - 1 else 0

/-- Finite labels for the winning pairs in the four stable classes. -/
private def winningClasses (m : ℕ) : Finset SeedClass :=
  Finset.univ.sigma fun r =>
    ((Finset.Icc 2 (m ^ 2 + 1)).filter (wins m r)).sigma (Finset.Ico 1)

private theorem mem_winningClasses {m : ℕ} {r : Fin 4} {c a : ℕ} :
    (⟨r, c, a⟩ : SeedClass) ∈ winningClasses m ↔
      2 ≤ c ∧ c ≤ m ^ 2 + 1 ∧ wins m r c ∧ 1 ≤ a ∧ a < c := by
  simp only [winningClasses, Finset.mem_sigma, Finset.mem_univ, true_and,
    Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, and_assoc]

private theorem card_winningClasses (m : ℕ) :
    (winningClasses m).card = ∑ r, winnerWeight m r := by
  simp only [winningClasses, winnerWeight, Finset.card_sigma, Nat.card_Ico,
    Finset.sum_filter]

/-- The winning labels with both seeds equal to one. -/
private def distinguishedClasses (m : ℕ) : Finset SeedClass :=
  (winningClasses m).filter fun i => i.2.1 = 2

/-- The winning labels with seed sum greater than two. -/
private def otherClasses (m : ℕ) : Finset SeedClass :=
  (winningClasses m).filter fun i => i.2.1 ≠ 2

private theorem card_distinguishedClasses {m : ℕ} (hm : 3 ≤ m) :
    (distinguishedClasses m).card = (Finset.univ.filter fun r => wins m r 2).card := by
  let label (r : Fin 4) : SeedClass := ⟨r, 2, 1⟩
  have hlabel : Function.Injective label := fun _ _ h => congrArg Sigma.fst h
  have hD : 2 ≤ m ^ 2 + 1 := by nlinarith
  have hset : distinguishedClasses m = (Finset.univ.filter fun r => wins m r 2).image label := by
    ext i
    rcases i with ⟨r, c, a⟩
    simp only [distinguishedClasses, Finset.mem_filter, mem_winningClasses,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, _, hw, ha, hac⟩, rfl⟩
      have : a = 1 := by omega
      exact ⟨r, hw, by subst a; rfl⟩
    · rintro ⟨r', hw, h⟩
      change (⟨r', 2, 1⟩ : SeedClass) = ⟨r, c, a⟩ at h
      cases h
      exact ⟨⟨by decide, hD, hw, by decide, by decide⟩, rfl⟩
  rw [hset, Finset.card_image_of_injective _ hlabel]

private theorem card_otherClasses (m : ℕ) :
    (otherClasses m).card = (winningClasses m).card - (distinguishedClasses m).card := by
  classical
  rw [otherClasses, distinguishedClasses, Finset.filter_not]
  exact Finset.card_sdiff_of_subset (Finset.filter_subset _ _)

private theorem win_two_of_four_le {m : ℕ} (hm : 4 ≤ m) (r : Fin 4) : wins m r 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  let z : ℤ := d
  let q : ℤ := z + 4
  let M : ℤ := q * (q ^ 2 + 1)
  let j₀ : ℤ := q ^ 3 - 2 * q ^ 2 + 5 * q + 2
  let j₁ : ℤ := q ^ 3 - 2 * q ^ 2 + q + 2
  have h₁ : 0 ≤ z := Int.natCast_nonneg _
  have h₂ : 0 ≤ z ^ 2 := by positivity
  have h₃ : 0 ≤ z ^ 3 := by positivity
  have h₄ : 0 ≤ z ^ 4 := by positivity
  have hcast : ((4 + d : ℕ) : ℤ) = q := by push_cast; dsimp [q, z]; ring
  unfold wins
  rw [hcast]
  change 2 * (q + 1) ^ 2 ≤ q * (residueMultiplier q r * 2 % M)
  fin_cases r
  · change 2 * (q + 1) ^ 2 ≤ q * (((q + 1) * (1 - q ^ 2) * 2) % M)
    have h : (q + 1) * (1 - q ^ 2) * 2 = j₀ + (-3) * M := by
      dsimp [j₀, M]
      ring
    rw [h, Int.add_mul_emod_self_right, Int.emod_eq_of_lt]
    · dsimp [j₀, q]
      nlinarith only [h₁, h₂, h₃, h₄]
    · dsimp [j₀, q]
      nlinarith only [h₁, h₂, h₃]
    · dsimp [j₀, M, q]
      nlinarith only [h₁, h₂]
  · change 2 * (q + 1) ^ 2 ≤ q * (((1 - q ^ 2) * 2) % M)
    have h : (1 - q ^ 2) * 2 = j₁ + (-1) * M := by
      dsimp [j₁, M]
      ring
    rw [h, Int.add_mul_emod_self_right, Int.emod_eq_of_lt]
    · dsimp [j₁, q]
      nlinarith only [h₁, h₂, h₃, h₄]
    · dsimp [j₁, q]
      nlinarith only [h₁, h₂, h₃]
    · dsimp [j₁, M, q]
      nlinarith only [h₁, h₂]
  · change 2 * (q + 1) ^ 2 ≤ q * (((q ^ 2 + 1) * 2) % M)
    rw [Int.emod_eq_of_lt]
    · dsimp [q]
      nlinarith only [h₁, h₂, h₃]
    · positivity
    · dsimp [M, q]
      nlinarith only [h₁, h₂, h₃]
  · change 2 * (q + 1) ^ 2 ≤ q * (((q + 1) ^ 2 * 2) % M)
    rw [Int.emod_eq_of_lt]
    · dsimp [q]
      nlinarith only [h₁, h₂, h₃]
    · positivity
    · dsimp [M, q]
      nlinarith only [h₁, h₂, h₃]

/-- The number of distinguished winning classes at parameter `m`. -/
def distinguishedWeight (m : ℕ) : ℕ := if m = 3 then 3 else 4

private theorem distinguished_card_eq {m : ℕ} (hm : 3 ≤ m) :
    (distinguishedClasses m).card = distinguishedWeight m := by
  rw [card_distinguishedClasses hm]
  by_cases h : m = 3
  · subst m
    decide
  · have hset : (Finset.univ.filter fun r => wins m r 2) = Finset.univ := by
      ext r
      simp [win_two_of_four_le (by omega : 4 ≤ m) r]
    simp [hset, distinguishedWeight, h]

/-- Admissible triples carry the initial seeds (a,b) and the original index parameter (t). -/
private def stableSeed (m start : ℕ) (p : ℕ × ℕ × ℕ) : Prop :=
  1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ p.1 + p.2.1 ≤ m ^ 2 + 1 ∧ 4 * start ≤ p.2.2

/-- The index class in the paper's (t+1) numbering is computed from (t). -/
private def indexClass (t : ℕ) : Fin 4 := ⟨t % 4, Nat.mod_lt _ (by decide)⟩

private theorem decode_mem {m start : ℕ} {i : SeedClass}
    (hi : i ∈ winningClasses m) (k : ℕ) :
    stableSeed m start (i.2.2, i.2.1 - i.2.2, blockIndex start i.1 k) ∧
      wins m (indexClass (blockIndex start i.1 k)) (i.2.2 + (i.2.1 - i.2.2)) := by
  rcases i with ⟨r, c, a⟩
  obtain ⟨_, hc, hw, ha, hac⟩ := mem_winningClasses.mp hi
  have hr : indexClass (blockIndex start r k) = r := by
    apply Fin.ext
    change (4 * (k + start) + r.val) % 4 = r.val
    have := r.isLt
    omega
  change stableSeed m start (a, c-a, blockIndex start r k) ∧
    wins m (indexClass (blockIndex start r k)) (a + (c-a))
  refine ⟨⟨ha, ?_, ?_, ?_⟩, ?_⟩
  · change 1 ≤ c - a
    omega
  · change a + (c - a) ≤ m ^ 2 + 1
    omega
  · change 4 * start ≤ 4 * (k + start) + r.val
    omega
  · rwa [hr, show a + (c - a) = c by omega]

private theorem encode_mem {m start : ℕ} {a b t : ℕ}
    (hp : stableSeed m start (a,b,t)) (hw : wins m (indexClass t) (a+b)) :
    (⟨indexClass t, a+b, a⟩ : SeedClass) ∈ winningClasses m ∧
      blockIndex start (indexClass t) (t / 4 - start) = t := by
  change 1 ≤ a ∧ 1 ≤ b ∧ a+b ≤ m ^ 2 + 1 ∧ 4 * start ≤ t at hp
  obtain ⟨ha, hb, hab, ht⟩ := hp
  refine ⟨mem_winningClasses.mpr ⟨by omega, hab, hw, ha, by omega⟩, ?_⟩
  unfold blockIndex indexClass
  change 4 * (t / 4 - start + start) + t % 4 = t
  omega

/-- The leading coefficient of the full critical-set count. -/
noncomputable def criticalCoefficient (m : ℕ) : ℝ :=
  ((∑ r, winnerWeight m r : ℕ) : ℝ) / (8 * Real.log m)

/-- The leading coefficient from the distinguished seed alone. -/
noncomputable def distinguishedCoefficient (m : ℕ) : ℝ :=
  (distinguishedWeight m : ℝ) / (8 * Real.log m)

/-- The leading coefficient from the non-distinguished seeds. -/
noncomputable def otherCoefficient (m : ℕ) : ℝ :=
  criticalCoefficient m - distinguishedCoefficient m

/-- The indexed values from the paper's distinguished seed at (t ge 2). -/
def distinguishedValues (f : ℕ → ℕ → ℕ → ℕ) : Set ℕ :=
  {n | ∃ t ≥ 2, f 1 1 t = n}

private theorem criticalCoefficient_pos {m : ℕ} (hm : 3 ≤ m) :
    0 < criticalCoefficient m := by
  have hsub := Finset.card_le_card (Finset.filter_subset (fun i : SeedClass => i.2.1 = 2)
    (winningClasses m))
  change (distinguishedClasses m).card ≤ (winningClasses m).card at hsub
  rw [card_winningClasses, distinguished_card_eq hm] at hsub
  have hd : 0 < distinguishedWeight m := by
    unfold distinguishedWeight
    split <;> decide
  have hlog : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  exact div_pos (by exact_mod_cast hd.trans_le hsub) (by positivity)

private theorem blockIndex_injective {start k l : ℕ} {r s : Fin 4}
    (h : blockIndex start r k = blockIndex start s l) : r = s ∧ k = l := by
  have hr := r.isLt
  have hs := s.isLt
  unfold blockIndex at h
  exact ⟨Fin.ext (by omega), by omega⟩

/-- Given eventual classification and collision-free indexing of the bounded seeds,
the total, distinguished, and non-distinguished counts have their stated coefficients
with bounded error as (x) grows. -/
private theorem critical_counts_isBigO {m start L : ℕ} (hm : 3 ≤ m)
    (f : ℕ → ℕ → ℕ → ℕ) (S : Set ℕ)
    (hgrowth : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a+b ≤ m ^ 2 + 1 →
      (∃ r, wins m r (a+b)) → ∃ A > (0 : ℝ), ∃ E : ℝ, ∀ᶠ t in atTop, |(f a b t : ℝ) - A * (m : ℝ) ^ (2 * t)| ≤ E)
    (hinj : Set.InjOn (fun p : ℕ × ℕ × ℕ => f p.1 p.2.1 p.2.2) {p | stableSeed m start p})
    (hclass : ∀ n > L, n ∈ S ↔ ∃ a b t : ℕ, stableSeed m start (a,b,t) ∧
      wins m (indexClass t) (a+b) ∧ f a b t = n) :
    0 < criticalCoefficient m ∧
    (fun x => ((window S x).card : ℝ) - criticalCoefficient m * Real.log x)
      =O[atTop] (fun _ => (1 : ℝ)) ∧
    (fun x => ((window (S ∩ distinguishedValues f) x).card : ℝ) -
      distinguishedCoefficient m * Real.log x) =O[atTop] (fun _ => (1 : ℝ)) ∧
    (fun x => ((window (S \ distinguishedValues f) x).card : ℝ) -
      otherCoefficient m * Real.log x) =O[atTop] (fun _ => (1 : ℝ)) := by
  classical
  let values (i : SeedClass) (k : ℕ) := f i.2.2 (i.2.1 - i.2.2) (blockIndex start i.1 k)
  have hvalues : Set.InjOn (fun p : SeedClass × ℕ => values p.1 p.2)
      {p | p.1 ∈ winningClasses m} := by
    rintro ⟨⟨r,c,a⟩, k⟩ hi ⟨⟨s,d,b⟩, l⟩ hj heq
    have hi' := (decode_mem (start := start) hi k).1
    have hj' := (decode_mem (start := start) hj l).1
    change stableSeed m start (a,c-a,blockIndex start r k) at hi'
    change stableSeed m start (b,d-b,blockIndex start s l) at hj'
    have he := hinj hi' hj' heq
    have ha : a = b := congrArg Prod.fst he
    have hab : c-a = d-b := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) he
    have ht : blockIndex start r k = blockIndex start s l :=
      congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) he
    obtain ⟨hr, hk⟩ := blockIndex_injective ht
    have hc : c = d := by
      change 1 ≤ a ∧ 1 ≤ c-a ∧ _ at hi'
      change 1 ≤ b ∧ 1 ≤ d-b ∧ _ at hj'
      omega
    subst_vars
    rfl
  let g (x : ℝ) := Real.log x / (8 * Real.log m)
  have hOne (i : SeedClass) (hi : i ∈ winningClasses m) :
      (fun x => ((window (Set.range (values i)) x).card : ℝ) - g x)
        =O[atTop] (fun _ => (1 : ℝ)) := by
    rcases i with ⟨r,c,a⟩
    obtain ⟨_, hc, hw, ha, hac⟩ := mem_winningClasses.mp hi
    obtain ⟨A, hA, E, hE⟩ := hgrowth a (c-a) ha (by omega) (by omega)
      ⟨r, by rwa [show a + (c-a) = c by omega]⟩
    exact residue_count_isBigO (by exact_mod_cast (show 1 < m by omega)) hA start r hE
  have hclass' (n : ℕ) (hn : L < n) : n ∈ S ↔ n ∈ indexedValues (winningClasses m) values := by
    rw [hclass n hn]
    constructor
    · rintro ⟨a,b,t,hseed,hw,hf⟩
      obtain ⟨hi, ht⟩ := encode_mem hseed hw
      exact ⟨⟨indexClass t,a+b,a⟩, hi, t / 4 - start, by simpa [values, ht] using hf⟩
    · rintro ⟨i,hi,k,hk⟩
      obtain ⟨hseed, hw⟩ := decode_mem (start := start) hi k
      exact ⟨i.2.2, i.2.1 - i.2.2, blockIndex start i.1 k, hseed, hw, hk⟩
  let earlyBound := ((Finset.range (max (4 * start) 2)).image (f 1 1)).sup id
  let cutoff := max L earlyBound
  have habove (n t : ℕ) (hn : cutoff < n) (he : f 1 1 t = n) :
      max (4 * start) 2 ≤ t := by
    apply le_of_not_gt
    intro ht
    have hmem := Finset.mem_image_of_mem (f 1 1) (Finset.mem_range.mpr ht)
    have hle : f 1 1 t ≤ earlyBound := Finset.le_sup (f := id) hmem
    exact (not_le_of_gt ((le_max_right L earlyBound).trans_lt hn)) (he ▸ hle)
  have hd (i : SeedClass) (hi : i ∈ winningClasses m) (k n : ℕ)
      (hn : cutoff < n) (he : values i k = n) :
      n ∈ distinguishedValues f ↔ i.2.1 = 2 := by
    rcases i with ⟨r,c,a⟩
    constructor
    · rintro ⟨t, _, ht⟩
      have hseed := (decode_mem (start := start) hi k).1
      have hdist : stableSeed m start (1,1,t) := by
        change 1 ≤ 1 ∧ 1 ≤ 1 ∧ 1+1 ≤ m ^ 2 + 1 ∧ 4 * start ≤ t
        exact ⟨le_rfl, le_rfl, by nlinarith, (le_max_left _ _).trans (habove n t hn ht)⟩
      have hcol := hinj hseed hdist (he.trans ht.symm)
      change (a,c-a,blockIndex start r k) = (1,1,t) at hcol
      have ha := congrArg Prod.fst hcol
      have hb := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hcol
      change a = 1 at ha
      change c-a = 1 at hb
      change c = 2
      omega
    · intro hc
      change c = 2 at hc
      subst c
      obtain ⟨_, _, _, ha, hac⟩ := mem_winningClasses.mp hi
      have ha' : a = 1 := by omega
      subst a
      change f 1 1 (blockIndex start r k) = n at he
      exact ⟨blockIndex start r k, (le_max_right _ _).trans (habove n _ hn he), he⟩
  have hsubcount (p : SeedClass → Prop) [DecidablePred p] (U : Set ℕ)
      (hU : ∀ n i k, cutoff < n → i ∈ winningClasses m → values i k = n → (n ∈ U ↔ p i)) :
      (fun x => ((window (S ∩ U) x).card : ℝ) - (((winningClasses m).filter p).card : ℝ) * g x)
        =O[atTop] (fun _ => (1 : ℝ)) := by
    apply count_of_classification ((winningClasses m).filter p) values g
      (fun i hi => hOne i (Finset.mem_filter.mp hi).1)
      (fun _ hi _ hj he => hvalues (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 he)
      cutoff
    intro n hn
    have hSn := hclass' n ((le_max_left _ _).trans_lt hn)
    constructor
    · rintro ⟨hs, hu⟩
      obtain ⟨i, hi, k, hk⟩ := hSn.mp hs
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, (hU n i k hn hi hk).mp hu⟩, k, hk⟩
    · rintro ⟨i, hi, k, hk⟩
      obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hi
      exact ⟨hSn.mpr ⟨i, hi, k, hk⟩, (hU n i k hn hi hk).mpr hp⟩
  have hDist := hsubcount (fun i => i.2.1 = 2) (distinguishedValues f)
    (fun n i k hn hi hk => hd i hi k n hn hk)
  have hOther := hsubcount (fun i => i.2.1 ≠ 2) (distinguishedValues f)ᶜ
    (fun n i k hn hi hk => not_congr (hd i hi k n hn hk))
  have hall := count_of_classification (winningClasses m) values g hOne hvalues L hclass'
  refine ⟨criticalCoefficient_pos hm, hall.congr (fun x => ?_) (fun _ => rfl),
    hDist.congr (fun x => ?_) (fun _ => rfl), hOther.congr (fun x => ?_) (fun _ => rfl)⟩
  · rw [criticalCoefficient, ← card_winningClasses]
    dsimp [g]
    ring
  · change ((window (S ∩ distinguishedValues f) x).card : ℝ) -
      ((distinguishedClasses m).card : ℝ) * g x = _
    rw [distinguishedCoefficient, ← distinguished_card_eq hm]
    dsimp [g]
    ring
  · change ((window (S \ distinguishedValues f) x).card : ℝ) -
      ((otherClasses m).card : ℝ) * g x = _
    have hle : (distinguishedClasses m).card ≤ (winningClasses m).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [card_otherClasses, Nat.cast_sub hle, otherCoefficient, criticalCoefficient,
      ← card_winningClasses, distinguishedCoefficient, ← distinguished_card_eq hm]
    dsimp [g]
    ring

/-- The nonnegative \(Q_m\)-walk value, as an element of the counting domain. -/
def qNatural (m a b t : ℕ) : ℕ := (qValue m t a b).toNat

private theorem boundedSeed_cast {m a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ m ^ 2 + 1) :
    BoundedSeed (m : ℤ) a b := by
  unfold BoundedSeed D
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb, by exact_mod_cast hab⟩

private theorem qValue_nonneg_of_bounded {m a b : ℤ}
    (hm : 3 ≤ m) {t : ℕ} (ht : 2 ≤ t) (hs : BoundedSeed m a b) :
    0 ≤ qValue m t a b := by
  apply nonneg_of_mul_nonneg_right _ (D_pos m)
  exact (sq_nonneg (m ^ t)).trans (q_size_bounds hm ht hs).1

private theorem qNatural_growth {m a b : ℕ} (hm : 3 ≤ m)
    (hs : BoundedSeed (m : ℤ) a b) :
    ∃ A > (0 : ℝ), ∃ E : ℝ, ∀ᶠ t in atTop,
      |(qNatural m a b t : ℝ) - A * (m : ℝ) ^ (2 * t)| ≤ E := by
  let d : ℝ := (m : ℝ) ^ 2 + 1
  let c : ℝ := (a : ℝ) + b
  let offset : ℝ := d * b - c
  have hd : 0 < d := by dsimp [d]; positivity
  have hc : 0 < c := by
    have hpos : 0 < a + b := by
      have := hs.1
      omega
    dsimp [c]
    exact_mod_cast hpos
  refine ⟨c / d, div_pos hc hd, |offset| / d, eventually_atTop.mpr ⟨2, fun t ht => ?_⟩⟩
  have hm' : (3 : ℤ) ≤ m := by exact_mod_cast hm
  have hcast : ((qNatural m a b t : ℕ) : ℤ) = qValue m t a b :=
    Int.toNat_of_nonneg (qValue_nonneg_of_bounded hm' ht hs)
  have hclosed := q_closed (m : ℤ) (by omega : 1 ≤ t) (a : ℤ) (b : ℤ)
  rw [← hcast, D] at hclosed
  have hreal : d * (qNatural m a b t : ℝ) =
      c * (m : ℝ) ^ (2 * t) + (sign t : ℝ) * offset := by
    have hpow : (m : ℝ) ^ (2 * t) = ((m : ℝ) ^ t) ^ 2 := by
      rw [Nat.mul_comm, pow_mul]
    rw [hpow]
    dsimp [offset, c, d]
    exact_mod_cast hclosed
  have hsplit : (qNatural m a b t : ℝ) - c / d * (m : ℝ) ^ (2 * t) =
      ((sign t : ℝ) * offset) / d := by
    apply (eq_div_iff hd.ne').mpr
    field_simp
    linear_combination hreal
  have hsign : |(sign t : ℝ)| = 1 := by
    rcases sign_cases t with he | he <;> norm_num [he]
  rw [hsplit, abs_div, abs_mul, hsign, one_mul, abs_of_pos hd]

private theorem wins_iff_recurrence_residue (m c : ℕ) (r : Fin 4) :
    wins m r c ↔ (c : ℤ) * ((m : ℤ) + 1) ^ 2 ≤
      (m : ℤ) * residue m r.val (c : ℤ) := by
  fin_cases r <;> rfl

private theorem qwinner_iff_seed {m n t : ℕ} (hm : 3 ≤ m) (ht : 8 ≤ t) :
    QWinnerAt (m : ℤ) t (n : ℤ) ↔
      ∃ a b : ℕ, stableSeed m 2 (a,b,t) ∧ wins m (indexClass t) (a+b) ∧
        qNatural m a b t = n := by
  have hm' : (3 : ℤ) ≤ m := by exact_mod_cast hm
  have hD : (D (m : ℤ)).toNat = m ^ 2 + 1 := by
    rw [D, ← Int.natCast_pow, ← Int.natCast_one, ← Int.natCast_add, Int.toNat_natCast]
  rw [← mem_winningValues hm' ht, winningValues, Finset.mem_image]
  constructor
  · rintro ⟨⟨c, j⟩, hmem, hval⟩
    obtain ⟨_, hc, hj, hwin⟩ := mem_winningSeeds.mp hmem
    rw [hD] at hc
    let b := j + 1
    let a := c - b
    have ha : 1 ≤ a := by
      change j < c - 1 at hj
      dsimp [a, b]
      omega
    have hb : 1 ≤ b := by dsimp [b]; omega
    have hab : a + b = c := by dsimp [a, b]; omega
    have hav : (a : ℤ) = (c : ℤ) - ((j : ℤ) + 1) := by
      dsimp [a, b]
      rw [Int.natCast_sub (by omega), Int.natCast_add, Int.natCast_one]
    have hbv : (b : ℤ) = (j : ℤ) + 1 := by simp [b]
    refine ⟨a, b, ⟨ha, hb, hab.trans_le hc, ht⟩, ?_, ?_⟩
    · rw [hab, wins_iff_recurrence_residue]
      exact hwin
    · unfold qNatural
      rw [hav, hbv, ← show seedValue (m : ℤ) t ⟨c,j⟩ =
          qValue m t ((c : ℤ) - ((j : ℤ) + 1)) ((j : ℤ) + 1) from rfl,
        hval, Int.toNat_natCast]
  · rintro ⟨a, b, hs, hw, he⟩
    have hs' := boundedSeed_cast hs.1 hs.2.1 hs.2.2.1
    have hpos : 1 ≤ b := hs.2.1
    have hsum : a + b ≤ m ^ 2 + 1 := hs.2.2.1
    have ha : 1 ≤ a := hs.1
    have hval : qValue m t a b = (n : ℤ) := by
      rw [← he, qNatural, Int.toNat_of_nonneg (qValue_nonneg_of_bounded hm' (by omega) hs')]
    refine ⟨⟨a+b,b-1⟩, mem_winningSeeds.mpr ?_, ?_⟩
    · change 2 ≤ a+b ∧ a+b ≤ (D (m : ℤ)).toNat ∧ b-1 < a+b-1 ∧
        ((a+b : ℕ) : ℤ) * ((m : ℤ) + 1) ^ 2 ≤ (m : ℤ) * residue m (t % 4) (a+b : ℕ)
      exact ⟨by omega, hD.symm ▸ hsum, by omega,
        (wins_iff_recurrence_residue m (a+b) (indexClass t)).mp hw⟩
    · change qValue m t (((a + b : ℕ) : ℤ) - (((b - 1 : ℕ) : ℤ) + 1))
        (((b - 1 : ℕ) : ℤ) + 1) = (n : ℤ)
      rw [Int.natCast_sub hpos, Int.natCast_add, Int.natCast_one,
        sub_add_cancel, add_sub_cancel_right, hval]

private theorem qNatural_injective {m : ℕ} (hm : 3 ≤ m) :
    Set.InjOn (fun p : ℕ × ℕ × ℕ => qNatural m p.1 p.2.1 p.2.2)
      {p | stableSeed m 2 p} := by
  rintro ⟨a,b,t⟩ ha ⟨a',b',t'⟩ ha' he
  have hm' : (3 : ℤ) ≤ m := by exact_mod_cast hm
  have hs := boundedSeed_cast ha.1 ha.2.1 ha.2.2.1
  have hs' := boundedSeed_cast ha'.1 ha'.2.1 ha'.2.2.1
  have ht : 2 ≤ t := le_trans (by decide : 2 ≤ 4 * 2) ha.2.2.2
  have ht' : 2 ≤ t' := le_trans (by decide : 2 ≤ 4 * 2) ha'.2.2.2
  have he' : (qNatural m a b t : ℤ) = (qNatural m a' b' t' : ℤ) :=
    congrArg (fun k : ℕ => (k : ℤ)) he
  rw [qNatural, qNatural, Int.toNat_of_nonneg (qValue_nonneg_of_bounded hm' ht hs),
    Int.toNat_of_nonneg (qValue_nonneg_of_bounded hm' ht' hs')] at he'
  obtain ⟨rfl, haeq, hbeq⟩ := q_bounded_injective hm' ht ht' hs hs' he'
  exact Prod.ext (by exact_mod_cast haeq) (Prod.ext (by exact_mod_cast hbeq) rfl)

/-- The counting theorem applied to the actual (Q_m)-walk values, with the
finite-index cutoff expressed using the recurrence classification's predicate. -/
private theorem qWinner_counts_isBigO {m L : ℕ} (hm : 3 ≤ m) (S : Set ℕ)
    (hclass : ∀ n > L, n ∈ S ↔ ∃ t ≥ 8, QWinnerAt (m : ℤ) t (n : ℤ)) :
    0 < criticalCoefficient m ∧
    (fun x => ((window S x).card : ℝ) - criticalCoefficient m * Real.log x)
      =O[atTop] (fun _ => (1 : ℝ)) ∧
    (fun x => ((window (S ∩ distinguishedValues (qNatural m)) x).card : ℝ) -
      distinguishedCoefficient m * Real.log x) =O[atTop] (fun _ => (1 : ℝ)) ∧
    (fun x => ((window (S \ distinguishedValues (qNatural m)) x).card : ℝ) -
      otherCoefficient m * Real.log x) =O[atTop] (fun _ => (1 : ℝ)) := by
  refine critical_counts_isBigO (start := 2) (L := L) hm (qNatural m) S
    (fun _ _ ha hb hab _ => qNatural_growth hm (boundedSeed_cast ha hb hab))
    (qNatural_injective hm) ?_
  intro n hn
  rw [hclass n hn]
  constructor
  · rintro ⟨t, ht, hq⟩
    obtain ⟨a, b, hs, hw, he⟩ := (qwinner_iff_seed hm ht).mp hq
    exact ⟨a, b, t, hs, hw, he⟩
  · rintro ⟨a,b,t,hs,hw,he⟩
    exact ⟨t, hs.2.2.2, (qwinner_iff_seed hm hs.2.2.2).mpr ⟨a,b,hs,hw,he⟩⟩

/-- The paper's critical set for (Q_m), including ties with (P_m). -/
def criticalSet (m : ℕ) : Set ℕ :=
  {n | ∃ q p : ℕ,
    MaxIndex ((m : ℤ) ^ 2 - 1) ((m : ℤ) ^ 2) (n : ℤ) q ∧
      MaxIndex ((m : ℤ) - 1) (m : ℤ) (n : ℤ) p ∧ p ≤ q}

/-- The product of the two consecutive (Q_m) coefficients at index 9. -/
private def criticalCutoff (m : ℕ) : ℕ :=
  (H (m : ℤ) 8 * ((m : ℤ) ^ 2 * H (m : ℤ) 7)).toNat

private theorem q_attains_nine {m n : ℕ} (hm : 3 ≤ m) (hn : criticalCutoff m < n) :
    Attains ((m : ℤ) ^ 2 - 1) ((m : ℤ) ^ 2) (8 + 1) (n : ℤ) := by
  have hm' : (3 : ℤ) ≤ m := by exact_mod_cast hm
  let A := H (m : ℤ) 8
  let B := (m : ℤ) ^ 2 * H (m : ℤ) 7
  have hA := H_closed (m : ℤ) 8
  have hB := q_coeff_closed (m : ℤ) (t := 8) (by decide)
  have he : sign 8 = 1 := by decide
  change D (m : ℤ) * A = ((m : ℤ) ^ 8) ^ 2 - sign 8 at hA
  change D (m : ℤ) * B = ((m : ℤ) ^ 8) ^ 2 + (m : ℤ) ^ 2 * sign 8 at hB
  rw [he] at hA hB
  have hBpos : 0 < B := by
    apply pos_of_mul_pos_right _ (D_pos (m : ℤ)).le
    rw [hB]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
  have hgap : A = B - 1 := by
    have hzero : D (m : ℤ) * (A - (B - 1)) = 0 := by
      unfold D at *
      linear_combination hA - hB
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (D_pos (m : ℤ)).ne')
  have hApos : 0 < A := by
    apply pos_of_mul_pos_right _ (D_pos (m : ℤ)).le
    rw [hA]
    have hpow : (3 : ℤ) ^ 8 ≤ (m : ℤ) ^ 8 := by gcongr
    norm_num at hpow
    nlinarith only [hpow]
  have hcut : A * B < (n : ℤ) := by
    change (A * B).toNat < n at hn
    have hcast := Int.ofNat_lt.mpr hn
    rwa [Int.toNat_of_nonneg (mul_nonneg hApos.le hBpos.le)] at hcast
  obtain ⟨a, b, ha, hb, hab⟩ :=
    positive_coin_of_gap hApos hBpos (show A = B + (-1) by omega) (by norm_num) hcut
  exact (q_attains_iff hm' (t := 8) (by decide)).mpr
    ⟨a, b, ha, hb, by simpa only [qValue, A, B, mul_comm b, mul_assoc] using hab⟩

/-- Every sufficiently large critical value has a qualifying index (t ge 8). -/
private theorem mem_criticalSet_iff_qWinner {m n : ℕ} (hm : 3 ≤ m) (hn : criticalCutoff m < n) :
    n ∈ criticalSet m ↔ ∃ t ≥ 8, QWinnerAt (m : ℤ) t (n : ℤ) := by
  have hm' : (3 : ℤ) ≤ m := by exact_mod_cast hm
  constructor
  · rintro ⟨q, p, hq, hp, hpq⟩
    have h9 : 8 + 1 ≤ q := hq.2 _ (q_attains_nine hm hn)
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    exact ⟨t, by omega, (qWinnerAt_iff_max_compare hm' t).mpr ⟨hq, p, hp, hpq⟩⟩
  · rintro ⟨t, _, ht⟩
    obtain ⟨hq, p, hp, hpq⟩ := (qWinnerAt_iff_max_compare hm' t).mp ht
    exact ⟨t + 1, p, hq, hp, hpq⟩

/-- Aliabadi's Question 6.2, with a bounded error as the real cutoff tends to infinity. -/
theorem criticalSet_counts {m : ℕ} (hm : 3 ≤ m) :
    (∃ C : ℝ, C = criticalCoefficient m ∧ 0 < C ∧
      (fun x => ((window (criticalSet m) x).card : ℝ) - C * Real.log x)
        =o[atTop] Real.log) ∧
    (fun x => ((window (criticalSet m) x).card : ℝ) - criticalCoefficient m * Real.log x)
      =O[atTop] (fun _ => (1 : ℝ)) ∧
    (fun x => ((window (criticalSet m ∩ distinguishedValues (qNatural m)) x).card : ℝ) -
      distinguishedCoefficient m * Real.log x) =O[atTop] (fun _ => (1 : ℝ)) ∧
    (fun x => ((window (criticalSet m \ distinguishedValues (qNatural m)) x).card : ℝ) -
      otherCoefficient m * Real.log x) =O[atTop] (fun _ => (1 : ℝ)) :=
  by
    obtain ⟨hpos, hfull, hdistinguished, hother⟩ :=
      qWinner_counts_isBigO hm (criticalSet m) (fun _ => mem_criticalSet_iff_qWinner hm)
    exact ⟨⟨criticalCoefficient m, rfl, hpos,
      hfull.trans_isLittleO Real.isLittleO_const_log_atTop⟩, hfull, hdistinguished, hother⟩

end AliabadiQ62
