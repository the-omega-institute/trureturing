/- GID: D5/S3/Combinatorics/SquareTilings/StageDegreeDrift
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop stage degree drift for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.StageBlockers

/-! Develop stage degree drift for the enumeration of square tilings of the binary cube. -/

namespace GKW

open scoped BigOperators

namespace GKWSquareStage

private theorem sum_card_le_union_add_overlap {I E : Type*} [DecidableEq I] [DecidableEq E]
    (s : Finset I) (A : I → Finset E) (overlap : ℕ)
    (hA : ∀ u ∈ s, ∀ w ∈ s, u ≠ w → ((A u) ∩ (A w)).card ≤ overlap) :
    (∑ u ∈ s, (A u).card) ≤ (s.biUnion A).card + s.card^2 * overlap := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert u s hu ih =>
    have hPrev := ih (fun v hv w hw => hA v (Finset.mem_insert_of_mem hv) w
      (Finset.mem_insert_of_mem hw))
    have hCross : ((A u) ∩ s.biUnion A).card ≤ s.card * overlap := by
      rw [Finset.inter_biUnion]
      refine Finset.card_biUnion_le_card_mul _ _ _ fun w hw => ?_
      exact hA u (Finset.mem_insert_self ..) w (Finset.mem_insert_of_mem hw)
        (fun he => hu (he ▸ hw))
    rw [Finset.sum_insert hu, Finset.biUnion_insert, Finset.card_insert_of_notMem hu]
    have hUnion := Finset.card_union_add_card_inter (A u) (s.biUnion A)
    nlinarith only [hPrev, hCross, hUnion, Nat.zero_le overlap,
      Nat.zero_le (s.card * overlap)]

variable {n : ℕ} {V : Type*} [DecidableEq V]

open Classical in
theorem blockers_card_lower (vertices : Fin n → Finset V) (v : V)
    (minDegree codegree : ℕ) (hsize : ∀ f, (vertices f).card = 4)
    (hcodegree : ∀ u w, w ≠ u →
      ((star vertices u).filter fun edge => w ∈ vertices edge).card ≤ codegree)
    (edge : Fin n) (he : edge ∈ star vertices v)
    (hdegree : ∀ u ∈ vertices edge, minDegree ≤ (star vertices u).card) :
    3 * minDegree ≤ (Finset.univ.filter (blocksAt vertices v edge)).card + 12 * codegree := by
  let s := (vertices edge).erase v
  let A := fun u => (star vertices u).filter fun f => v ∉ vertices f
  have hve : v ∈ vertices edge := (Finset.mem_filter.mp he).2
  have hs : s.card = 3 := by
    dsimp [s]
    rw [Finset.card_erase_of_mem hve, hsize]
  have hSets : s.biUnion A = Finset.univ.filter (blocksAt vertices v edge) := by
    ext f
    rw [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨u, hu, huf⟩
      have ⟨he, hvf⟩ := Finset.mem_filter.mp (show f ∈ (star vertices u).filter
        (fun f => v ∉ vertices f) from huf)
      exact ⟨Finset.mem_univ _, hvf, u, (Finset.mem_erase.mp hu).2, (Finset.mem_filter.mp he).2⟩
    · rintro ⟨_, hvf, u, hue, huf⟩
      refine ⟨u, Finset.mem_erase.mpr ⟨fun e => hvf (e ▸ huf), hue⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huf⟩, hvf⟩
  have hIntersection (u w : V) (huw : u ≠ w) : (A u ∩ A w).card ≤ codegree := by
    apply (Finset.card_le_card (show A u ∩ A w ⊆ (star vertices u).filter
      (fun f => w ∈ vertices f) from ?_)).trans (hcodegree u w huw.symm)
    intro f hf
    obtain ⟨hfu, hfw⟩ := Finset.mem_inter.mp hf
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hfu).1,
      (Finset.mem_filter.mp (Finset.mem_filter.mp hfw).1).2⟩
  have hA (u : V) (hu : u ∈ s) : minDegree ≤ (A u).card + codegree := by
    have hneq : v ≠ u := (Finset.mem_erase.mp hu).1.symm
    have hSplit :
        (A u).card + ((star vertices u).filter fun f => v ∈ vertices f).card =
          (star vertices u).card := by
      simpa only [A, not_not] using
        Finset.card_filter_add_card_filter_not (s := star vertices u) (fun f => v ∉ vertices f)
    have hDeg := hdegree u (Finset.mem_erase.mp hu).2
    have hCode := hcodegree u v hneq
    omega
  have hLower : s.card * minDegree ≤ ∑ u ∈ s, ((A u).card + codegree) := by
    simpa using Finset.sum_le_sum (s := s) (f := fun _ => minDegree)
      (g := fun u => (A u).card + codegree) hA
  have hUpper := sum_card_le_union_add_overlap s A codegree
    (fun u _ w _ h => hIntersection u w h)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hs] at hLower
  rw [hSets, hs] at hUpper
  omega

theorem survivingDegree_mean_bounds (vertices : Fin n → Finset V) (v : V)
    {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (minDegree maxDegree codegree : ℕ) (hsize : ∀ f, (vertices f).card = 4)
    (hmin : ∀ edge, ∀ u ∈ vertices edge, minDegree ≤ (star vertices u).card)
    (hmax : ∀ u, (star vertices u).card ≤ maxDegree)
    (hcodegree : ∀ u w, w ≠ u →
      ((star vertices u).filter fun edge => w ∈ vertices edge).card ≤ codegree) :
    ((star vertices v).card : ℝ) * (1 - p) ^ (3 * maxDegree) ≤
      gkwBernoulliMean p (survivingDegree (star vertices v) (blocksAt vertices v)) ∧
    gkwBernoulliMean p (survivingDegree (star vertices v) (blocksAt vertices v)) ≤
      ((star vertices v).card : ℝ) * (1 - p) ^ (3 * minDegree - 12 * codegree) := by
  classical
  have hbase : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  have hbase₁ : 1 - p ≤ 1 := sub_le_self 1 hp
  rw [survivingDegree_mean]
  constructor
  · calc
      _ = ∑ _ ∈ star vertices v, (1 - p) ^ (3 * maxDegree) := by simp
      _ ≤ _ := Finset.sum_le_sum fun edge he =>
        pow_le_pow_of_le_one hbase hbase₁ (blockers_card_le vertices v maxDegree hsize hmax edge he)
  · calc
      _ ≤ ∑ _ ∈ star vertices v, (1 - p) ^ (3 * minDegree - 12 * codegree) :=
        Finset.sum_le_sum fun edge he => pow_le_pow_of_le_one hbase hbase₁ (by
          have h := blockers_card_lower vertices v minDegree codegree hsize hcodegree edge he (hmin edge)
          omega)
      _ = _ := by simp

private theorem pow_sub_pow_le_mul {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    {m k : ℕ} (hmk : m ≤ k) :
    (1 - p)^m - (1 - p)^k ≤ p * (k - m : ℝ) := by
  have hbase := sub_nonneg.mpr hp₁
  have hpow₁ : (1 - p)^m ≤ 1 := pow_le_one₀ hbase (sub_le_self 1 hp)
  have hpow : (1 - p)^(k - m) ≤ 1 := pow_le_one₀ hbase (sub_le_self 1 hp)
  have hBern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -p by linarith) (k - m)
  have hDiff : 1 - (1 - p)^(k - m) ≤ p * (k - m : ℝ) := by
    rw [← Nat.cast_sub hmk, sub_eq_add_neg 1 p]
    linarith
  have hEq : (1 - p)^k = (1 - p)^m * (1 - p)^(k - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmk]
  rw [hEq, ← mul_one_sub]
  calc
    _ ≤ 1 * (1 - (1 - p)^(k - m)) := mul_le_mul_of_nonneg_right hpow₁ (sub_nonneg.mpr hpow)
    _ ≤ _ := by simpa using hDiff

theorem survivingDegree_mean_drift (vertices : Fin n → Finset V) (v : V)
    {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (center gap codegree : ℕ) (hsize : ∀ f, (vertices f).card = 4)
    (hmin : ∀ edge, ∀ u ∈ vertices edge, center - gap ≤ (star vertices u).card)
    (hmax : ∀ u, (star vertices u).card ≤ center + gap)
    (hcodegree : ∀ u w, w ≠ u →
      ((star vertices u).filter fun edge => w ∈ vertices edge).card ≤ codegree) :
    |gkwBernoulliMean p (survivingDegree (star vertices v) (blocksAt vertices v)) -
      ((star vertices v).card : ℝ) * (1 - p) ^ (3 * center)| ≤
      ((star vertices v).card : ℝ) * (p * (3 * gap + 12 * codegree)) := by
  obtain ⟨hlower, hupper⟩ := survivingDegree_mean_bounds vertices v hp hp₁
    (center - gap) (center + gap) codegree hsize hmin hmax hcodegree
  let degree : ℝ := (star vertices v).card
  have hdegree : 0 ≤ degree := by dsimp [degree]; positivity
  have hUpperPower := pow_sub_pow_le_mul hp hp₁
    (show 3 * (center - gap) - 12 * codegree ≤ 3 * center by omega)
  have hLowerPower := pow_sub_pow_le_mul hp hp₁
    (show 3 * center ≤ 3 * (center + gap) by omega)
  have hUpperGap : (3 * center : ℝ) - ((3 * (center - gap) - 12 * codegree : ℕ) : ℝ) ≤
      3 * gap + 12 * codegree := by
    have hNat : 3 * center ≤ (3 * gap + 12 * codegree) + (3 * (center - gap) - 12 * codegree) :=
      by omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast hNat)
  have hLowerGap : (3 * (center + gap) : ℝ) - 3 * center ≤ 3 * gap + 12 * codegree := by
    have : (0 : ℝ) ≤ codegree := by positivity
    linarith
  apply abs_le.mpr
  push_cast at hUpperPower hLowerPower
  have hU := mul_le_mul_of_nonneg_left
    (hUpperPower.trans (mul_le_mul_of_nonneg_left hUpperGap hp)) hdegree
  have hL := mul_le_mul_of_nonneg_left
    (hLowerPower.trans (mul_le_mul_of_nonneg_left hLowerGap hp)) hdegree
  dsimp [degree] at hU hL
  constructor <;> nlinarith only [hlower, hupper, hU, hL]

end GKWSquareStage

end GKW
