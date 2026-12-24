/- GID: D5/S3/Arith/Additive/MoreiraVersteegen/TwoColor
   generality: I
   mirror-B: D5/B/S3/Arith/Additive/MoreiraVersteegen/TwoColor
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Data.Nat.Pairing, mathlib/module/Mathlib.Analysis.SpecificLimits.Basic]
   utility: none
   digest: Two colors suffice for each prescribed divergent growth function, and every fixed coloring fails for some divergent growth function. -/

import D5.S3.Arith.Additive.MoreiraVersteegen.InfiniteAssembly
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Moreira–Versteegen, Question 9.5 (#46382)

For a prescribed divergent `H`, protect one gap in each stage by alternating
the colors along that gap. The test point leaves room to translate both
selected elements of the first summand within the same stage.
-/

namespace MoreiraVersteegen

open Filter
open scoped Pointwise Topology

attribute [local instance] Classical.propDecidable

private noncomputable def prefixCount (C : Set ℕ) (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun c => c ∈ C)).card

private def stageGap (k : ℕ) : ℕ := (Nat.unpair k).1 + 1

private theorem stageGap_recurs {d : ℕ} (hd : 0 < d) (K : ℕ) :
    ∃ k ≥ K, stageGap k = d := by
  refine ⟨Nat.pair (d - 1) K, Nat.right_le_pair _ _, ?_⟩
  simp only [stageGap, Nat.unpair_pair]
  omega

private theorem stage_endpoints {H : ℕ+ → ℕ+} (hH : Tendsto H atTop atTop) :
    ∃ (T : ℕ → ℕ) (N : ℕ → ℕ+), T 0 = 0 ∧ StrictMono T ∧
      ∀ k, T k < (N k : ℕ) ∧ (k + 1) * (T k + 1) ≤ (H (N k) : ℕ) ∧
        T (k + 1) = (N k : ℕ) + (k + 1) := by
  have step (k t : ℕ) :
      ∃ n : ℕ+, t < (n : ℕ) ∧ (k + 1) * (t + 1) ≤ (H n : ℕ) := by
    let bound : ℕ+ := ⟨(k + 1) * (t + 1), Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)⟩
    obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp hH bound
    let n := max K (Nat.succPNat t)
    have hn : t + 1 ≤ (n : ℕ) := le_max_right K (Nat.succPNat t)
    exact ⟨n, by omega, hK n (le_max_left _ _)⟩
  choose next hnext using step
  let T : ℕ → ℕ := Nat.rec 0 (fun k t => (next k t : ℕ) + (k + 1))
  let N (k : ℕ) : ℕ+ := next k (T k)
  have hs (k : ℕ) : T (k + 1) = (N k : ℕ) + (k + 1) := rfl
  refine ⟨T, N, rfl, strictMono_nat_of_lt_succ (fun k => ?_), fun k => ?_⟩
  · have ht : T k < (N k : ℕ) := (hnext k (T k)).1
    rw [hs]
    omega
  · exact ⟨(hnext k (T k)).1, (hnext k (T k)).2, hs k⟩

private theorem stage_exists {T : ℕ → ℕ} (hT : StrictMono T) (x : ℕ) :
    ∃ k, x ≤ T (k + 1) :=
  ⟨x, (Nat.le_succ x).trans hT.le_apply⟩

private noncomputable def stageOf {T : ℕ → ℕ} (hT : StrictMono T) (x : ℕ) : ℕ :=
  Nat.find (stage_exists hT x)

private theorem stageOf_eq {T : ℕ → ℕ} (hT : StrictMono T) {k x : ℕ}
    (hlo : T k < x) (hhi : x ≤ T (k + 1)) : stageOf hT x = k := by
  unfold stageOf
  refine (Nat.find_eq_iff (stage_exists hT x)).2 ⟨hhi, fun j hj => ?_⟩
  exact not_le_of_gt ((hT.monotone (Nat.succ_le_of_lt hj)).trans_lt hlo)

private def stripe (d x : ℕ) : Fin 2 :=
  ⟨(x / d) % 2, Nat.mod_lt _ (by decide)⟩

private theorem stripe_ne_add_gap {d : ℕ} (hd : 0 < d) (x : ℕ) :
    stripe d x ≠ stripe d (x + d) := by
  intro h
  have heq := congrArg Fin.val h
  change (x / d) % 2 = ((x + d) / d) % 2 at heq
  rw [Nat.add_div_right x hd] at heq
  omega

private noncomputable def stageColor {T : ℕ → ℕ} (hT : StrictMono T) (x : ℕ) : Fin 2 :=
  stripe (stageGap (stageOf hT x)) x

private theorem prefix_count_le_stage_start {T : ℕ → ℕ} (hT : StrictMono T)
    {k n a b : ℕ} {B C : Set ℕ} {i : Fin 2} (ha : a ∈ B) (hb : b ∈ B) (hab : a < b)
    (hgap : stageGap k = b - a) (hmargin : b ≤ k + 1)
    (hend : T (k + 1) = n + (k + 1)) (hadd : B + C ⊆ {x | stageColor hT x = i}) :
    prefixCount C n ≤ T k := by
  have hsubset : (Finset.Icc 1 n).filter (fun c => c ∈ C) ⊆ Finset.Icc 1 (T k) := by
    intro c hc
    obtain ⟨hcI, hcC⟩ := Finset.mem_filter.mp hc
    obtain ⟨hcpos, hcn⟩ := Finset.mem_Icc.mp hcI
    refine Finset.mem_Icc.mpr ⟨hcpos, ?_⟩
    by_contra! hTc
    have hstageA : stageOf hT (a + c) = k := stageOf_eq hT (by omega) (by omega)
    have hstageB : stageOf hT (b + c) = k := stageOf_eq hT (by omega) (by omega)
    have hcolorA : stageColor hT (a + c) = i := hadd (Set.mem_add.mpr ⟨a, ha, c, hcC, rfl⟩)
    have hcolorB : stageColor hT (b + c) = i := hadd (Set.mem_add.mpr ⟨b, hb, c, hcC, rfl⟩)
    unfold stageColor at hcolorA hcolorB
    rw [hstageA, hgap] at hcolorA
    rw [hstageB, hgap] at hcolorB
    have htranslate : b + c = (a + c) + (b - a) := by omega
    rw [htranslate] at hcolorB
    exact stripe_ne_add_gap (by omega : 0 < b - a) _ (hcolorA.trans hcolorB.symm)
  calc
    prefixCount C n ≤ (Finset.Icc 1 (T k)).card := Finset.card_le_card hsubset
    _ = T k := by simp [Nat.card_Icc]

/-- For every divergent positive-natural `H`, a coloring using both colors on
positive integers works for every monochromatic sumset whose first summand
contains two distinct elements. -/
theorem question_9_5 (H : ℕ+ → ℕ+) (hH : Tendsto H atTop atTop) :
    ∃ χ : ℕ → Fin 2,
      (∀ i : Fin 2, ∃ x : ℕ, 0 < x ∧ χ x = i) ∧
      ∀ (i : Fin 2) (B C : Set ℕ),
        (∃ a b : ℕ, a ∈ B ∧ b ∈ B ∧ a < b) →
        B + C ⊆ {x | χ x = i} → sourceGrowthZero C H := by
  obtain ⟨T, N, hT0, hT, hstage⟩ := stage_endpoints hH
  refine ⟨stageColor hT, ?_, ?_⟩
  · have hT1 : 2 ≤ T 1 := by
      have hN0 : 1 ≤ (N 0 : ℕ) := (N 0).2
      calc
        2 ≤ (N 0 : ℕ) + 1 := Nat.add_le_add_right hN0 1
        _ = T 1 := (hstage 0).2.2.symm
    have hstageOne : stageOf hT 1 = 0 :=
      stageOf_eq hT (by simp [hT0]) ((Nat.le_succ 1).trans hT1)
    have hstageTwo : stageOf hT 2 = 0 := stageOf_eq hT (by simp [hT0]) hT1
    have hgap0 : stageGap 0 = 1 := by
      simp only [stageGap, Nat.unpair_zero] <;> decide
    intro i
    have hlt := i.isLt
    by_cases hi : i.val = 0
    · have hi' : i = 0 := Fin.ext hi
      refine ⟨2, by decide, ?_⟩
      simp only [stageColor, hstageTwo, hgap0, hi'] <;> decide
    · have hi' : i = 1 := Fin.ext (by change i.val = 1; omega)
      refine ⟨1, by decide, ?_⟩
      simp only [stageColor, hstageOne, hgap0, hi'] <;> decide
  intro i B C hB hadd
  obtain ⟨a, b, ha, hb, hab⟩ := hB
  intro δ hδ K
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  obtain ⟨k, hk, hgap⟩ :=
    stageGap_recurs (by omega : 0 < b - a) (max (K : ℕ) (max b m))
  have hKk : (K : ℕ) ≤ k := (le_max_left _ _).trans hk
  have hbk : b ≤ k := (le_max_left b m).trans ((le_max_right _ _).trans hk)
  have hmk : m ≤ k := (le_max_right b m).trans ((le_max_right _ _).trans hk)
  obtain ⟨hTN, hHk, hend⟩ := hstage k
  have hcount := prefix_count_le_stage_start hT ha hb hab hgap (by omega) hend hadd
  refine ⟨N k, hKk.trans (hT.le_apply.trans hTN.le), ?_⟩
  let s : ℝ := ((k + 1 : ℕ) : ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  have hHpos : (0 : ℝ) < ((H (N k)).val : ℝ) := by exact_mod_cast (H (N k)).2
  have hmul : prefixCount C (N k : ℕ) * (k + 1) < (H (N k) : ℕ) := by
    calc
      prefixCount C (N k : ℕ) * (k + 1) ≤ T k * (k + 1) := Nat.mul_le_mul_right _ hcount
      _ < (T k + 1) * (k + 1) := mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.succ_pos _)
      _ = (k + 1) * (T k + 1) := Nat.mul_comm _ _
      _ ≤ (H (N k) : ℕ) := hHk
  change (prefixCount C (N k : ℕ) : ℝ) / ((H (N k)).val : ℝ) < δ
  calc
    (prefixCount C (N k : ℕ) : ℝ) / ((H (N k)).val : ℝ) < 1 / s := by
      apply (div_lt_div_iff₀ hHpos hs).2
      rw [one_mul]
      dsimp [s]
      exact_mod_cast hmul
    _ < δ := by
      have hms : (m : ℝ) < s := by
        dsimp [s]
        exact_mod_cast (show m < k + 1 by omega)
      have hsmall := (div_lt_iff₀ hδ).1 (hm.trans hms)
      exact (div_lt_iff₀ hs).2 (by simpa only [mul_comm] using hsmall)

private theorem fin_two_eq_of_ne_of_ne {x y z : Fin 2} (hxy : x ≠ y) (hyz : y ≠ z) :
    x = z := by
  have hxy' : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have hyz' : y.val ≠ z.val := fun h => hyz (Fin.ext h)
  apply Fin.ext
  have hx := x.isLt
  have hy := y.isLt
  have hz := z.isLt
  omega

private theorem infinite_equal_shifts (χ : ℕ → Fin 2) :
    ∃ d : ℕ, (d = 1 ∨ d = 2) ∧
      {c : ℕ | 1 ≤ c ∧ χ (1 + c) = χ ((1 + d) + c)}.Infinite := by
  let adjacent : Set ℕ := {c | 1 ≤ c ∧ χ (1 + c) = χ (2 + c)}
  by_cases h : adjacent.Infinite
  · exact ⟨1, Or.inl rfl, h⟩
  · have hfinite : adjacent.Finite := Classical.not_not.mp h
    obtain ⟨M, hM⟩ := hfinite.bddAbove
    have hne (c : ℕ) (hc : M < c) : χ (1 + c) ≠ χ (2 + c) := by
      intro heq
      exact (not_le_of_gt hc) (hM (show c ∈ adjacent from ⟨by omega, heq⟩))
    refine ⟨2, Or.inr rfl, (Set.Ioi_infinite M).mono ?_⟩
    intro c hc
    have hcM : M < c := hc
    have hnext : χ (2 + c) ≠ χ (3 + c) := by
      have h := hne (c + 1) (by omega)
      convert h using 2 <;> omega
    exact ⟨by omega, fin_two_eq_of_ne_of_ne (hne c hcM) hnext⟩

private theorem infinite_monochromatic_shifts (χ : ℕ → Fin 2) :
    ∃ (d : ℕ) (i : Fin 2), (d = 1 ∨ d = 2) ∧
      {c : ℕ | 1 ≤ c ∧ χ (1 + c) = i ∧ χ ((1 + d) + c) = i}.Infinite := by
  obtain ⟨d, hd, hinfinite⟩ := infinite_equal_shifts χ
  let shifts (i : Fin 2) : Set ℕ :=
    {c | 1 ≤ c ∧ χ (1 + c) = i ∧ χ ((1 + d) + c) = i}
  have hcover : {c : ℕ | 1 ≤ c ∧ χ (1 + c) = χ ((1 + d) + c)} ⊆ shifts 0 ∪ shifts 1 := by
    rintro c ⟨hc, heq⟩
    have hi : χ (1 + c) = 0 ∨ χ (1 + c) = 1 := by
      have hlt := (χ (1 + c)).isLt
      by_cases hz : (χ (1 + c)).val = 0
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext (by change (χ (1 + c)).val = 1; omega))
    rcases hi with hzero | hone
    · exact Or.inl ⟨hc, hzero, heq.symm.trans hzero⟩
    · exact Or.inr ⟨hc, hone, heq.symm.trans hone⟩
  rcases Set.infinite_union.mp (hinfinite.mono hcover) with hzero | hone
  · exact ⟨d, 0, hd, hzero⟩
  · exact ⟨d, 1, hd, hone⟩

private theorem prefixCount_tendsto {C : Set ℕ} (hC : C ⊆ Set.Ici 1) (hinfinite : C.Infinite) :
    Tendsto (fun N : ℕ+ => prefixCount C (N : ℕ)) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro m
  obtain ⟨s, hsC, hs⟩ := hinfinite.exists_subset_card_eq m
  obtain ⟨M, hM⟩ := s.bddAbove
  refine ⟨Nat.succPNat M, fun N hN => ?_⟩
  have hMN : M ≤ (N : ℕ) := (Nat.le_succ M).trans hN
  rw [← hs]
  apply Finset.card_le_card
  intro c hc
  have hcC : c ∈ C := hsC hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hC hcC, (hM hc).trans hMN⟩, hcC⟩

/-- Each fixed two-coloring admits a divergent `H` for which Equation (2)
fails on a monochromatic sumset with first summand `{1, 2}` or `{1, 3}`
and infinite second summand. -/
theorem question_9_5_fixed_coloring_fails (χ : ℕ → Fin 2) :
    ∃ (H : ℕ+ → ℕ+) (i : Fin 2) (B C : Set ℕ),
      Tendsto H atTop atTop ∧ B ⊆ Set.Ici 1 ∧ C ⊆ Set.Ici 1 ∧
      B.ncard = 2 ∧ (B = {1, 2} ∨ B = {1, 3}) ∧ C.Infinite ∧
      B + C ⊆ {x | χ x = i} ∧ ¬ sourceGrowthZero C H ∧
      Tendsto (fun N : ℕ+ =>
        (((Finset.Icc 1 (N : ℕ)).filter (fun c => c ∈ C)).card : ℝ) /
          ((H N).val : ℝ)) atTop (𝓝 1) := by
  obtain ⟨d, i, hd, hinfinite⟩ := infinite_monochromatic_shifts χ
  let C : Set ℕ := {c | 1 ≤ c ∧ χ (1 + c) = i ∧ χ ((1 + d) + c) = i}
  let H (N : ℕ+) : ℕ+ := Nat.succPNat (prefixCount C (N : ℕ))
  have hC : C ⊆ Set.Ici 1 := fun _ hc => hc.1
  have hcount := prefixCount_tendsto hC hinfinite
  have hH : Tendsto H atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro m
    obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp hcount (m : ℕ)
    refine ⟨K, fun N hN => ?_⟩
    change (m : ℕ) ≤ prefixCount C (N : ℕ) + 1
    exact (hK N hN).trans (Nat.le_succ _)
  have hlimit : Tendsto (fun N : ℕ+ =>
      (prefixCount C (N : ℕ) : ℝ) / ((H N).val : ℝ)) atTop (𝓝 1) := by
    simpa [H, Nat.succPNat, Nat.cast_succ, Function.comp_def] using
      (tendsto_natCast_div_add_atTop (𝕜 := ℝ) 1).comp hcount
  have hfail : ¬ sourceGrowthZero C H := by
    intro hzero
    have hev : ∀ᶠ N : ℕ+ in atTop,
        (1 / 2 : ℝ) < (prefixCount C (N : ℕ) : ℝ) / ((H N).val : ℝ) :=
      hlimit.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev
    obtain ⟨N, hKN, hsmall⟩ := hzero (1 / 2) (by norm_num) K
    exact (not_lt_of_gt (hK N hKN)) hsmall
  refine ⟨H, i, {1, 1 + d}, C, hH, ?_, hC, ?_, ?_, hinfinite, ?_, hfail, hlimit⟩
  · intro b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl
    · exact Nat.le_refl 1
    · change 1 ≤ 1 + d
      omega
  · exact Set.ncard_pair (by rcases hd with rfl | rfl <;> decide)
  · rcases hd with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro x hx
    obtain ⟨b, hb, c, hc, rfl⟩ := Set.mem_add.mp hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl
    · exact hc.2.1
    · exact hc.2.2

end MoreiraVersteegen
