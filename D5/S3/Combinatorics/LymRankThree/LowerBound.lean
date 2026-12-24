/- GID: D5/S3/Combinatorics/LymRankThree/LowerBound
   generality: G
   mirror-B: D5/B/S3/Combinatorics/LymRankThree/LowerBound
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Ordered edge and triangle counts give a uniform rank-three weight lower bound. -/

import D5.S3.Combinatorics.LymRankThree.CommonNeighbors
import D5.S3.Combinatorics.LymRankThree.Family
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Cast

/-! Ordered edge and triangle counts give a uniform rank-three weight lower bound. -/

noncomputable section

namespace D5.S3.Combinatorics.LymRankThree

open Finset
open scoped BigOperators Classical

variable {V : Type*} [DecidableEq V] [Fintype V]
variable {F : Finset (Finset V)}

local instance activeVertexFintype (F : Finset (Finset V)) : Fintype (ActiveVertex F) :=
  inferInstanceAs (Fintype {v : V // ({v} : Finset V) ∉ F})

/-- The members of the family of size exactly `k`. -/
private def rankLayer (F : Finset (Finset V)) (k : ℕ) : Finset (Finset V) :=
  F.filter fun s => s.card = k

omit [DecidableEq V] [Fintype V] in
@[simp] private theorem mem_rankLayer {k : ℕ} {s : Finset V} :
    s ∈ rankLayer F k ↔ s ∈ F ∧ s.card = k :=
  mem_filter

private def unorderedPair (F : Finset (Finset V)) (uv : ActiveVertex F × ActiveVertex F) :
    Finset V :=
  {uv.1.val, uv.2.val}

private def orderedPresentPairs (F : Finset (Finset V)) :
    Finset (ActiveVertex F × ActiveVertex F) :=
  (univ : Finset (ActiveVertex F)).offDiag.filter fun uv => unorderedPair F uv ∈ F

private theorem orderedPresentPairs_fiber_card (hF : RankThreeMaximal F)
    {s : Finset V} (hs : s ∈ rankLayer F 2) :
    ((orderedPresentPairs F).filter fun uv => unorderedPair F uv = s).card = 2 := by
  obtain ⟨hmem, hcard⟩ := mem_rankLayer.mp hs
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hcard
  let x' : ActiveVertex F := ⟨x, fun h =>
    hF.singleton_vertex_not_mem_of_one_lt_card hmem (by omega) h (by simp)⟩
  let y' : ActiveVertex F := ⟨y, fun h =>
    hF.singleton_vertex_not_mem_of_one_lt_card hmem (by omega) h (by simp)⟩
  have hxy' : x' ≠ y' := fun h => hxy (congrArg Subtype.val h)
  have hfiber : (orderedPresentPairs F).filter (fun uv => unorderedPair F uv = {x, y}) =
      {(x', y'), (y', x')} := by
    ext ⟨u, v⟩
    simp only [orderedPresentPairs, mem_filter, mem_offDiag, mem_univ, true_and,
      mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hne, _⟩, heq⟩
      have hu : u.val ∈ ({x, y} : Finset V) := by rw [← heq]; simp [unorderedPair]
      have hv : v.val ∈ ({x, y} : Finset V) := by rw [← heq]; simp [unorderedPair]
      simp only [mem_insert, mem_singleton] at hu hv
      have hu' : u = x' ∨ u = y' := hu.imp Subtype.ext Subtype.ext
      have hv' : v = x' ∨ v = y' := hv.imp Subtype.ext Subtype.ext
      grind
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨hxy', hmem⟩, rfl⟩
      · exact ⟨⟨hxy'.symm, by simpa [unorderedPair, x', y', pair_comm y x] using hmem⟩,
          pair_comm _ _⟩
  rw [hfiber, card_pair_eq_two_iff]
  exact fun h => hxy' (congrArg Prod.fst h)

/-- The ordered absent pairs and the two orientations of each rank-two member
partition the distinct ordered active pairs. -/
private theorem orderedEdgeCount_add_two_mul_rankTwo (hF : RankThreeMaximal F) :
    orderedEdgeCount (absentPairGraph F) + 2 * (rankLayer F 2).card =
      Fintype.card (ActiveVertex F) * Fintype.card (ActiveVertex F) -
        Fintype.card (ActiveVertex F) := by
  have hPresent : (orderedPresentPairs F).card = 2 * (rankLayer F 2).card := by
    rw [card_eq_sum_card_fiberwise (f := unorderedPair F) (t := rankLayer F 2) (by
      intro uv huv
      have h := mem_filter.mp (show uv ∈ orderedPresentPairs F from huv)
      have hne := (mem_offDiag.mp h.1).2.2
      exact mem_rankLayer.mpr ⟨h.2, card_pair_eq_two_iff.mpr
        (fun heq => hne (Subtype.ext heq))⟩)]
    calc
      _ = ∑ _s ∈ rankLayer F 2, (2 : ℕ) :=
        sum_congr rfl fun _ hs => orderedPresentPairs_fiber_card hF hs
      _ = _ := by simp [mul_comm]
  have hAbsent :
      ((univ : Finset (ActiveVertex F)).offDiag.filter (fun uv => unorderedPair F uv ∉ F)) =
        (univ.filter fun uv : ActiveVertex F × ActiveVertex F =>
          (absentPairGraph F).Adj uv.1 uv.2) := by
    ext uv
    constructor
    · intro huv
      obtain ⟨hdistinct, hmissing⟩ := mem_filter.mp huv
      exact mem_filter.mpr ⟨mem_univ _, (mem_offDiag.mp hdistinct).2.2, hmissing⟩
    · intro huv
      have hadj := (mem_filter.mp huv).2
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hadj.1⟩, hadj.2⟩
  have hPartition := card_filter_add_card_filter_not
    (s := (univ : Finset (ActiveVertex F)).offDiag) (fun uv => unorderedPair F uv ∈ F)
  rw [← orderedPresentPairs, hPresent, hAbsent, ← orderedEdgeCount,
    offDiag_card, card_univ, add_comm] at hPartition
  exact hPartition

private def unorderedTriple (F : Finset (Finset V))
    (uvw : ActiveVertex F × ActiveVertex F × ActiveVertex F) : Finset V :=
  {uvw.1.val, uvw.2.1.val, uvw.2.2.val}

private def orderedTriangles (F : Finset (Finset V)) :
    Finset (ActiveVertex F × ActiveVertex F × ActiveVertex F) :=
  univ.filter fun uvw => (absentPairGraph F).Adj uvw.1 uvw.2.1 ∧
    (absentPairGraph F).Adj uvw.1 uvw.2.2 ∧ (absentPairGraph F).Adj uvw.2.1 uvw.2.2

private theorem orderedTriangles_fiber_card (hF : RankThreeMaximal F)
    (hEmpty : (∅ : Finset V) ∉ F) {s : Finset V} (hs : s ∈ rankLayer F 3) :
    ((orderedTriangles F).filter fun uvw => unorderedTriple F uvw = s).card = 6 := by
  obtain ⟨hmem, hcard⟩ := mem_rankLayer.mp hs
  have hactive (v : V) (hv : v ∈ s) : ({v} : Finset V) ∉ F :=
    fun h => hF.singleton_vertex_not_mem_of_one_lt_card hmem (by omega) h hv
  have hadj := (hF.triple_mem_iff_graph_triangle hEmpty hcard hactive).mp hmem
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hcard
  let x' : ActiveVertex F := ⟨x, hactive x (by simp)⟩
  let y' : ActiveVertex F := ⟨y, hactive y (by simp)⟩
  let z' : ActiveVertex F := ⟨z, hactive z (by simp)⟩
  have hxy' : x' ≠ y' := fun h => hxy (congrArg Subtype.val h)
  have hxz' : x' ≠ z' := fun h => hxz (congrArg Subtype.val h)
  have hyz' : y' ≠ z' := fun h => hyz (congrArg Subtype.val h)
  have hclass (u : ActiveVertex F) (hu : u.val ∈ ({x, y, z} : Finset V)) :
      u = x' ∨ u = y' ∨ u = z' := by
    simp only [mem_insert, mem_singleton] at hu
    exact hu.imp Subtype.ext (Or.imp Subtype.ext Subtype.ext)
  have hfiber : (orderedTriangles F).filter (fun uvw => unorderedTriple F uvw = {x, y, z}) =
      {(x', y', z'), (x', z', y'), (y', x', z'), (y', z', x'), (z', x', y'), (z', y', x')} := by
    ext ⟨u, v, w⟩
    simp only [orderedTriangles, mem_filter, mem_univ, true_and, mem_insert,
      mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨huv, huw, hvw⟩, heq⟩
      have hu : u.val ∈ ({x, y, z} : Finset V) := by rw [← heq]; simp [unorderedTriple]
      have hv : v.val ∈ ({x, y, z} : Finset V) := by rw [← heq]; simp [unorderedTriple]
      have hw : w.val ∈ ({x, y, z} : Finset V) := by rw [← heq]; simp [unorderedTriple]
      have h₁ := hclass u hu
      have h₂ := hclass v hv
      have h₃ := hclass w hw
      have h₄ := huv.ne
      have h₅ := huw.ne
      have h₆ := hvw.ne
      grind
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      all_goals
        refine ⟨⟨hadj _ _ ?_ ?_ ?_, hadj _ _ ?_ ?_ ?_, hadj _ _ ?_ ?_ ?_⟩, ?_⟩
        · simp [x', y', z']
        · simp [x', y', z']
        · first | exact hxy' | exact hxz' | exact hyz' | exact hxy'.symm |
            exact hxz'.symm | exact hyz'.symm
        · simp [x', y', z']
        · simp [x', y', z']
        · first | exact hxy' | exact hxz' | exact hyz' | exact hxy'.symm |
            exact hxz'.symm | exact hyz'.symm
        · simp [x', y', z']
        · simp [x', y', z']
        · first | exact hxy' | exact hxz' | exact hyz' | exact hxy'.symm |
            exact hxz'.symm | exact hyz'.symm
        · ext a
          simp [unorderedTriple, x', y', z', or_comm, or_left_comm]
  rw [hfiber]
  simp [card_insert_of_notMem, hxy', hxz', hyz', Ne.symm hxy', Ne.symm hxz', Ne.symm hyz']

/-- Each rank-three member gives exactly six ordered triangles. -/
private theorem orderedTriangleCount_eq_six_mul_rankThree (hF : RankThreeMaximal F)
    (hEmpty : (∅ : Finset V) ∉ F) :
    orderedTriangleCount (absentPairGraph F) = 6 * (rankLayer F 3).card := by
  change (orderedTriangles F).card = _
  rw [card_eq_sum_card_fiberwise (f := unorderedTriple F) (t := rankLayer F 3) (by
    rintro ⟨u, v, w⟩ huv
    have h := (mem_filter.mp (show (u, v, w) ∈ orderedTriangles F from huv)).2
    have hcard : (unorderedTriple F (u, v, w)).card = 3 :=
      card_triple_eq_three_iff.mpr
        ⟨fun e => h.1.ne (Subtype.ext e), fun e => h.2.1.ne (Subtype.ext e),
          fun e => h.2.2.ne (Subtype.ext e)⟩
    have hActive : ∀ a ∈ unorderedTriple F (u, v, w), ({a} : Finset V) ∉ F := by
      intro a ha
      simp only [unorderedTriple, mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      exacts [u.property, v.property, w.property]
    refine mem_rankLayer.mpr ⟨(hF.triple_mem_iff_pairs_absent hEmpty hcard hActive).mpr ?_,
      hcard⟩
    intro a ha b hb hab
    simp only [unorderedTriple, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first | contradiction | exact h.1.2 | exact h.2.1.2 | exact h.2.2.2 |
      exact (((absentPairGraph F).adj_comm _ _).mp h.1).2 | exact (((absentPairGraph F).adj_comm _ _).mp h.2.1).2 |
      exact (((absentPairGraph F).adj_comm _ _).mp h.2.2).2)]
  calc
    _ = ∑ _s ∈ rankLayer F 3, (6 : ℕ) :=
      sum_congr rfl fun _ hs => orderedTriangles_fiber_card hF hEmpty hs
    _ = _ := by simp [mul_comm]

/-- Each ground vertex accounts for either a singleton member or an active vertex. -/
private theorem rankOne_card_add_active :
    (rankLayer F 1).card + Fintype.card (ActiveVertex F) = Fintype.card V := by
  let singletonEmbedding : V ↪ Finset V :=
    ⟨fun v => {v}, fun _ _ h => singleton_inj.mp h⟩
  have hsingletons : rankLayer F 1 =
      (univ.filter fun v : V => ({v} : Finset V) ∈ F).map singletonEmbedding := by
    ext s
    constructor
    · intro hs
      obtain ⟨hmem, v, rfl⟩ := (mem_rankLayer.mp hs).imp_right card_eq_one.mp
      exact mem_map.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hmem⟩, rfl⟩
    · intro hs
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hs
      exact mem_rankLayer.mpr ⟨(mem_filter.mp hv).2, card_singleton _⟩
  have hactive : Fintype.card (ActiveVertex F) =
      (univ.filter fun v : V => ({v} : Finset V) ∉ F).card :=
    Fintype.card_subtype _
  rw [hsingletons, card_map, hactive, card_filter_add_card_filter_not, card_univ]

omit [DecidableEq V] in
private theorem lymWeight_eq_rankLayers (hF : RankThreeMaximal F) (hEmpty : (∅ : Finset V) ∉ F) :
    lymWeight F =
      ((rankLayer F 1).card : ℝ) / Fintype.card V +
      ((rankLayer F 2).card : ℝ) / (Fintype.card V).choose 2 +
      ((rankLayer F 3).card : ℝ) / (Fintype.card V).choose 3 := by
  have hcard (s : Finset V) (hs : s ∈ F) : 1 ≤ s.card ∧ s.card ≤ 3 := by
    refine ⟨?_, hF.card_le_three hs⟩
    by_contra! h
    exact hEmpty (card_eq_zero.mp (by omega : s.card = 0) ▸ hs)
  have hsum (k : ℕ) :
      ∑ _s ∈ rankLayer F k, (1 : ℝ) / (Fintype.card V).choose k =
        ((rankLayer F k).card : ℝ) / (Fintype.card V).choose k := by
    rw [sum_const, nsmul_eq_mul, mul_one_div]
  have hone := hsum 1
  rw [Nat.choose_one_right] at hone
  rw [← hone, ← hsum 2, ← hsum 3]
  simp only [lymWeight, rankLayer, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro s hs
  obtain ⟨hl, hu⟩ := hcard s hs
  interval_cases s.card <;> simp_all

private theorem cast_choose_three {N : ℕ} (hN : 2 ≤ N) :
    (N.choose 3 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) / 6 := by
  have h : (N.descFactorial 3 : ℝ) = 6 * (N.choose 3 : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose N 3)
  rw [show (3 : ℕ) = 2 + 1 by rfl, Nat.descFactorial_succ, Nat.cast_mul,
    Nat.cast_sub hN, Nat.cast_descFactorial_two] at h
  push_cast at h
  linear_combination -h / 6

/-- The exact weight in terms of the two ordered graph counts. -/
private theorem lymWeight_eq_orderedCounts (hF : RankThreeMaximal F)
    (hEmpty : (∅ : Finset V) ∉ F) (hN : 3 ≤ Fintype.card V) :
    let N : ℝ := Fintype.card V
    let m : ℝ := Fintype.card (ActiveVertex F)
    let D : ℝ := orderedEdgeCount (absentPairGraph F)
    let U : ℝ := orderedTriangleCount (absentPairGraph F)
    lymWeight F = 1 - m / N + (m ^ 2 - m - D) / (N * (N - 1)) +
      U / (N * (N - 1) * (N - 2)) := by
  dsimp only
  let N : ℝ := Fintype.card V
  let m : ℝ := Fintype.card (ActiveVertex F)
  let D : ℝ := orderedEdgeCount (absentPairGraph F)
  let U : ℝ := orderedTriangleCount (absentPairGraph F)
  let a : ℝ := (rankLayer F 1).card
  let P : ℝ := (rankLayer F 2).card
  let T : ℝ := (rankLayer F 3).card
  have ha : a + m = N := by
    dsimp only [a, m, N]
    exact_mod_cast rankOne_card_add_active (F := F)
  have hp : D + 2 * P = m ^ 2 - m := by
    have h := orderedEdgeCount_add_two_mul_rankTwo hF
    have hle : Fintype.card (ActiveVertex F) ≤
        Fintype.card (ActiveVertex F) * Fintype.card (ActiveVertex F) := by
      simpa [pow_two] using (Nat.le_self_pow (by decide : 2 ≠ 0) (Fintype.card (ActiveVertex F)))
    have h' := congrArg (fun k : ℕ => (k : ℝ)) h
    push_cast [Nat.cast_sub hle] at h'
    simpa only [D, P, m, pow_two] using h'
  have ht : U = 6 * T := by
    dsimp only [U, T]
    exact_mod_cast orderedTriangleCount_eq_six_mul_rankThree hF hEmpty
  have hN' : (3 : ℝ) ≤ N := by
    dsimp only [N]
    exact_mod_cast hN
  have hzero : N ≠ 0 := by linarith
  rw [lymWeight_eq_rankLayers hF hEmpty, Nat.cast_choose_two ℝ, cast_choose_three (by omega)]
  change a / N + P / (N * (N - 1) / 2) + T / (N * (N - 1) * (N - 2) / 6) =
    1 - m / N + (m ^ 2 - m - D) / (N * (N - 1)) + U / (N * (N - 1) * (N - 2))
  have haWeight : a / N = 1 - m / N := by
    rw [show a = N - m by linarith, sub_div, div_self hzero]
  rw [haWeight, show m ^ 2 - m - D = 2 * P by linarith, ht,
    div_div_eq_mul_div, div_div_eq_mul_div, mul_comm P 2, mul_comm T 6]

private theorem orderedEdgeCount_add_card_le (hF : RankThreeMaximal F) :
    orderedEdgeCount (absentPairGraph F) + Fintype.card (ActiveVertex F) ≤
      Fintype.card (ActiveVertex F) * Fintype.card (ActiveVertex F) := by
  have h := orderedEdgeCount_add_two_mul_rankTwo hF
  have hcard := Nat.le_self_pow (by decide : 2 ≠ 0) (Fintype.card (ActiveVertex F))
  rw [pow_two] at hcard
  omega

private theorem lymWeight_ge_density (hF : RankThreeMaximal F) (hEmpty : (∅ : Finset V) ∉ F)
    (hN : 3 ≤ Fintype.card V) (hm : 0 < Fintype.card (ActiveVertex F)) :
    let N : ℝ := Fintype.card V
    let m : ℝ := Fintype.card (ActiveVertex F)
    let t := m / N
    let p := (orderedEdgeCount (absentPairGraph F) : ℝ) / m ^ 2
    1 - t + t ^ 2 * (1 - p) + t ^ 3 * max 0 (p * (2 * p - 1)) - 1 / N ≤ lymWeight F := by
  let N : ℝ := Fintype.card V
  let m : ℝ := Fintype.card (ActiveVertex F)
  let D : ℝ := orderedEdgeCount (absentPairGraph F)
  let U : ℝ := orderedTriangleCount (absentPairGraph F)
  let t := m / N
  let p := D / m ^ 2
  change 1 - t + t ^ 2 * (1 - p) + t ^ 3 * max 0 (p * (2 * p - 1)) - 1 / N ≤ lymWeight F
  have hN' : (3 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hN
  have hN₀ : 0 < N := by linarith
  have hN₁ : 0 < N - 1 := by linarith
  have hN₂ : 0 < N - 2 := by linarith
  have hm₀ : 0 < m := by dsimp only [m]; exact_mod_cast hm
  have hmN : m ≤ N := by
    dsimp only [m, N]
    exact_mod_cast Fintype.card_le_of_embedding (activeVertexEmbedding F)
  have hD : D + m ≤ m ^ 2 := by
    dsimp only [D, m]
    rw [pow_two]
    exact_mod_cast orderedEdgeCount_add_card_le hF
  have hU : 0 ≤ U := Nat.cast_nonneg _
  have hpairDen : N * (N - 1) ≤ N ^ 2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (by linarith) hN₀.le
  have htripleDen : N * (N - 1) * (N - 2) ≤ N ^ 3 := by
    rw [pow_succ]
    exact mul_le_mul hpairDen (by linarith) hN₂.le (sq_nonneg N)
  have hpair :
      t ^ 2 * (1 - p) - m / N ^ 2 ≤ (m ^ 2 - m - D) / (N * (N - 1)) := by
    calc
      _ = (m ^ 2 - m - D) / N ^ 2 := by
        dsimp only [t, p]
        field_simp [hN₀.ne', hm₀.ne']
        ring
      _ ≤ _ := div_le_div_of_nonneg_left (by linarith) (mul_pos hN₀ hN₁) hpairDen
  have htrianglePolynomial : m ^ 3 * (p * (2 * p - 1)) ≤ U := by
    apply (mul_le_mul_iff_right₀ hm₀).mp
    calc
      m * (m ^ 3 * (p * (2 * p - 1))) = 2 * D ^ 2 - m ^ 2 * D := by
        dsimp only [p]
        field_simp [hm₀.ne']
      _ ≤ m * U := orderedTriangleCount_lower_bound (absentPairGraph F)
  have htriangle :
      t ^ 3 * max 0 (p * (2 * p - 1)) ≤ U / (N * (N - 1) * (N - 2)) := by
    calc
      _ = (m ^ 3 * max 0 (p * (2 * p - 1))) / N ^ 3 := by
        dsimp only [t]
        rw [div_pow, div_mul_eq_mul_div]
      _ ≤ U / N ^ 3 := by
        apply div_le_div_of_nonneg_right _ (pow_nonneg hN₀.le _)
        rw [mul_max_of_nonneg _ _ (pow_nonneg hm₀.le 3), mul_zero]
        exact max_le hU htrianglePolynomial
      _ ≤ _ := div_le_div_of_nonneg_left hU (mul_pos (mul_pos hN₀ hN₁) hN₂) htripleDen
  have herror : m / N ^ 2 ≤ 1 / N := by
    calc
      _ ≤ N / N ^ 2 := div_le_div_of_nonneg_right hmN (sq_nonneg N)
      _ = _ := by field_simp [hN₀.ne']
  have hweight : lymWeight F = 1 - t + (m ^ 2 - m - D) / (N * (N - 1)) +
      U / (N * (N - 1) * (N - 2)) := lymWeight_eq_orderedCounts hF hEmpty hN
  linarith only [hweight, hpair, htriangle, herror]

/-- The scalar lower bound for the singleton reduction. -/
private theorem scalar_lower_bound {t p : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (1 : ℝ) / 2 ≤ 1 - t + t ^ 2 * (1 - p) + t ^ 3 * max 0 (p * (2 * p - 1)) := by
  by_cases h : p ≤ 1 / 2
  · have hFactor : 2 * p - 1 ≤ 0 := by linarith
    rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hp.1 hFactor)]
    have hGap : 0 ≤ (1 - t) ^ 2 / 2 + t ^ 2 * (1 / 2 - p) :=
      add_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
        (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h))
    calc
      (1 : ℝ) / 2 ≤ 1 / 2 + ((1 - t) ^ 2 / 2 + t ^ 2 * (1 / 2 - p)) :=
        le_add_of_nonneg_right hGap
      _ = _ := by ring
  · have hFactor : 0 ≤ 2 * p - 1 := by linarith [lt_of_not_ge h]
    rw [max_eq_right (mul_nonneg hp.1 hFactor)]
    let q : ℝ := p - 1 / 2
    have hCoeff : 0 ≤ (4 - t) / 8 := by linarith [ht.2]
    have hGap : 0 ≤ t / 2 * (2 * t * q - (1 - t) / 2) ^ 2 +
        (4 - t) / 8 * (1 - t) ^ 2 :=
      add_nonneg (mul_nonneg (div_nonneg ht.1 (by norm_num)) (sq_nonneg _))
        (mul_nonneg hCoeff (sq_nonneg _))
    calc
      (1 : ℝ) / 2 ≤
          1 / 2 + (t / 2 * (2 * t * q - (1 - t) / 2) ^ 2 + (4 - t) / 8 * (1 - t) ^ 2) :=
        le_add_of_nonneg_right hGap
      _ = _ := by
        dsimp only [q]
        ring

/-- A uniform finite-size bound, including families with singleton or empty members. -/
theorem lymWeight_ge_half_sub_inv (hF : RankThreeMaximal F) (hN : 3 ≤ Fintype.card V) :
    (1 : ℝ) / 2 - 1 / Fintype.card V ≤ lymWeight F := by
  let N : ℝ := Fintype.card V
  let m : ℝ := Fintype.card (ActiveVertex F)
  let D : ℝ := orderedEdgeCount (absentPairGraph F)
  have hN' : (3 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hN
  have hN₀ : 0 < N := by linarith
  have herror : 0 ≤ 1 / N := by positivity
  change 1 / 2 - 1 / N ≤ lymWeight F
  by_cases hEmpty : (∅ : Finset V) ∈ F
  · rw [hF.eq_singleton_empty hEmpty, lymWeight_singleton_empty]
    linarith
  by_cases hm : 0 < Fintype.card (ActiveVertex F)
  · have hm₀ : 0 < m := by dsimp only [m]; exact_mod_cast hm
    have ht : m / N ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg hm₀.le hN₀.le, (div_le_one hN₀).mpr ?_⟩
      dsimp only [m, N]
      exact_mod_cast Fintype.card_le_of_embedding (activeVertexEmbedding F)
    have hp : D / m ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (Nat.cast_nonneg _) (sq_nonneg m),
        (div_le_one (pow_pos hm₀ 2)).mpr ?_⟩
      dsimp only [D, m]
      rw [pow_two]
      have h := orderedEdgeCount_add_card_le hF
      exact_mod_cast (by omega : orderedEdgeCount (absentPairGraph F) ≤
        Fintype.card (ActiveVertex F) * Fintype.card (ActiveVertex F))
    exact (sub_le_sub_right (scalar_lower_bound ht hp) _).trans
      (lymWeight_ge_density hF hEmpty hN hm)
  · have hmZero : Fintype.card (ActiveVertex F) = 0 := by omega
    have hD := orderedEdgeCount_add_card_le hF
    rw [hmZero] at hD
    have hDZero : orderedEdgeCount (absentPairGraph F) = 0 := by omega
    rw [lymWeight_eq_orderedCounts hF hEmpty hN]
    rw [hmZero, hDZero]
    change 1 / 2 - 1 / N ≤ 1 - (↑(0 : ℕ) : ℝ) / N +
      ((↑(0 : ℕ) : ℝ) ^ 2 - ↑(0 : ℕ) - ↑(0 : ℕ)) / (N * (N - 1)) +
      (orderedTriangleCount (absentPairGraph F) : ℝ) / (N * (N - 1) * (N - 2))
    simp only [Nat.cast_zero, zero_div, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    have hnonneg : 0 ≤ (orderedTriangleCount (absentPairGraph F) : ℝ) /
        (N * (N - 1) * (N - 2)) :=
      div_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hN₀.le (by linarith)) (by linarith))
    linarith

end D5.S3.Combinatorics.LymRankThree
