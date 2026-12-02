/- GID: D5/S3/StatisticalMechanics/KisrhombilleVertexCoordination
   generality: I
   mirror-B: D5/B/S3/StatisticalMechanics/KisrhombilleVertexCoordination
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Vertex-rooted coordination in the triangular-lattice inclusion graph. -/

import D5.S3.StatisticalMechanics.KisrhombilleFaceCoordination

/-! Coordination at a vertex of the shared triangular-lattice simplex-inclusion graph. -/

noncomputable section

namespace D5.S3.StatisticalMechanics.KisrhombilleVertexCoordination

open KisrhombilleFaceCoordination (Simplex support graph polygon polygon_mem polygon_card)
open D5.S3.Combinatorics.PositionSets.VertexPositionRatioRefutation (potential_dist)

/-- The lattice vertex at the origin. -/
def root : Simplex := (0, 0, 0)

/-- Shortest-walk distance from the lattice vertex at the origin. -/
def distance (s : Simplex) : ℕ := graph.dist root s

private def offsets : Fin 6 → ℤ × ℤ × ℤ
  | 0 => (0, 0, 0)
  | 1 => (1, 0, 1)
  | 2 => (0, 1, 1)
  | 3 => (1, 1, 2)
  | 4 => (1, 1, 1)
  | 5 => (1, 1, 3)

/-- Maximum absolute doubled lattice coordinate after applying the simplex-type offsets. -/
def score (s : Simplex) : ℤ :=
  let offset := offsets s.1
  let i := s.2.1
  let j := s.2.2
  max |2 * i + offset.1| (max |2 * j + offset.2.1| |2 * (i + j) + offset.2.2|)

private lemma score_le (t : Fin 6) (i j n : ℤ) :
    score (t, i, j) ≤ n ↔
      (-n ≤ 2 * i + (offsets t).1 ∧ 2 * i + (offsets t).1 ≤ n) ∧
      (-n ≤ 2 * j + (offsets t).2.1 ∧ 2 * j + (offsets t).2.1 ≤ n) ∧
      (-n ≤ 2 * (i + j) + (offsets t).2.2 ∧ 2 * (i + j) + (offsets t).2.2 ≤ n) := by
  simp [score, abs_le]

private lemma score_nonneg (s : Simplex) : 0 ≤ score s := by
  rcases s with ⟨t, i, j⟩
  exact (abs_nonneg _).trans (le_max_left _ _)

private lemma score_root : score root = 0 := by decide

private lemma score_zero (s : Simplex) : score s = 0 ↔ s = root := by
  constructor
  · rcases s with ⟨t, i, j⟩
    intro h
    have hn := (score_le t i j 0).mp h.le
    fin_cases t <;> simp only [offsets] at hn
    · have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      simp [root, hi, hj]
    all_goals omega
  · rintro rfl
    exact score_root

set_option maxHeartbeats 2000000 in
-- Check the finite support constraints for every ordered pair of simplex tags.
private lemma score_step (s t : Simplex) (h : graph.Adj s t) : score s ≤ score t + 1 := by
  rcases s with ⟨s, i, j⟩
  rcases t with ⟨t, p, q⟩
  generalize he : score (t, p, q) = n
  have hn := (score_le t p q n).mp he.le
  clear he
  fin_cases s <;> fin_cases t
  all_goals
    simp only [graph, support, Finset.insert_subset_iff, Finset.singleton_subset_iff,
      Finset.mem_insert, Finset.mem_singleton, ne_eq, Prod.ext_iff] at h
    simp only [score_le, offsets] at hn ⊢
    repeat' constructor
    all_goals omega (config := {splitMinMax := false})

private lemma descent_of_le {s t : Simplex} (h : graph.Adj s t)
    (ht : score t ≤ score s - 1) :
    ∃ u : Simplex, graph.Adj s u ∧ score u + 1 = score s :=
  ⟨t, h, by have := score_step s t h; omega⟩

private lemma descent_via {s e t : Simplex} (hse : graph.Adj s e) (het : graph.Adj e t)
    (ht : score t ≤ score s - 2) :
    ∃ u : Simplex, graph.Adj s u ∧ score u + 1 = score s :=
  descent_of_le hse (by have := score_step e t het; omega)

private lemma vertex_descent (i j : ℤ) (h : 0 < score (0, i, j)) :
    ∃ u : Simplex, graph.Adj (0, i, j) u ∧ score u + 1 = score (0, i, j) := by
  generalize hn : score (0, i, j) = n at h ⊢
  have hb := (score_le 0 i j n).mp hn.le
  have hne : i ≠ 0 ∨ j ≠ 0 := by
    by_contra! hzero
    have hz : score (0, i, j) = 0 := by simpa [hzero.1, hzero.2, root] using score_root
    omega
  by_cases hi : 0 < i
  · by_cases hj : j < 0
    · rw [← hn]
      apply descent_via (e := (3, i - 1, j)) (t := (0, i - 1, j + 1))
      · simp [graph, support, Prod.ext_iff]
      · simp [graph, support, Prod.ext_iff]
      · rw [hn]
        simp only [score_le, offsets] at hb ⊢
        omega
    · rw [← hn]
      apply descent_via (e := (1, i - 1, j)) (t := (0, i - 1, j))
      · simp [graph, support, Prod.ext_iff]
      · simp [graph, support, Prod.ext_iff]
      · rw [hn]
        simp only [score_le, offsets] at hb ⊢
        omega
  · by_cases hi' : i < 0
    · by_cases hj : 0 < j
      · rw [← hn]
        apply descent_via (e := (3, i, j - 1)) (t := (0, i + 1, j - 1))
        · simp [graph, support, Prod.ext_iff]
        · simp [graph, support, Prod.ext_iff]
        · rw [hn]
          simp only [score_le, offsets] at hb ⊢
          omega
      · rw [← hn]
        apply descent_via (e := (1, i, j)) (t := (0, i + 1, j))
        · simp [graph, support, Prod.ext_iff]
        · simp [graph, support, Prod.ext_iff]
        · rw [hn]
          simp only [score_le, offsets] at hb ⊢
          omega
    · by_cases hj : 0 < j
      · rw [← hn]
        apply descent_via (e := (2, i, j - 1)) (t := (0, i, j - 1))
        · simp [graph, support, Prod.ext_iff]
        · simp [graph, support, Prod.ext_iff]
        · rw [hn]
          simp only [score_le, offsets] at hb ⊢
          omega
      · rw [← hn]
        apply descent_via (e := (2, i, j)) (t := (0, i, j + 1))
        · simp [graph, support, Prod.ext_iff]
        · simp [graph, support, Prod.ext_iff]
        · rw [hn]
          simp only [score_le, offsets] at hb ⊢
          omega

set_option maxHeartbeats 2000000 in
-- The affine inequalities select a lower-scoring member of the incident simplices.
private lemma score_descent (s : Simplex) (h : 0 < score s) :
    ∃ t : Simplex, graph.Adj s t ∧ score t + 1 = score s := by
  rcases s with ⟨t, i, j⟩
  fin_cases t
  · exact vertex_descent i j h
  · have hb := (score_le 1 i j _).mp le_rfl
    have hd : score (0, i, j) ≤ score (1, i, j) - 1 ∨
        score (0, i + 1, j) ≤ score (1, i, j) - 1 ∨
        score (4, i, j) ≤ score (1, i, j) - 1 ∨
        score (5, i, j - 1) ≤ score (1, i, j) - 1 := by
      simp only [score_le, offsets] at hb ⊢
      omega (config := {splitMinMax := false})
    rcases hd with hd | hd | hd | hd
    · exact descent_of_le (t := (0, i, j)) (by simp [graph, support, Prod.ext_iff]) hd
    · exact descent_of_le (t := (0, i + 1, j)) (by simp [graph, support, Prod.ext_iff]) hd
    · exact descent_of_le (t := (4, i, j)) (by simp [graph, support, Prod.ext_iff]) hd
    · exact descent_of_le (t := (5, i, j - 1)) (by simp [graph, support, Prod.ext_iff]) hd
  · have hb := (score_le 2 i j _).mp le_rfl
    have hd : score (0, i, j) ≤ score (2, i, j) - 1 ∨
        score (0, i, j + 1) ≤ score (2, i, j) - 1 ∨
        score (4, i, j) ≤ score (2, i, j) - 1 ∨
        score (5, i - 1, j) ≤ score (2, i, j) - 1 := by
      simp only [score_le, offsets] at hb ⊢
      omega (config := {splitMinMax := false})
    rcases hd with hd | hd | hd | hd
    · exact descent_of_le (t := (0, i, j)) (by simp [graph, support, Prod.ext_iff]) hd
    · exact descent_of_le (t := (0, i, j + 1)) (by simp [graph, support, Prod.ext_iff]) hd
    · exact descent_of_le (t := (4, i, j)) (by simp [graph, support, Prod.ext_iff]) hd
    · exact descent_of_le (t := (5, i - 1, j)) (by simp [graph, support, Prod.ext_iff]) hd
  · have hb := (score_le 3 i j _).mp le_rfl
    have hd : score (0, i + 1, j) ≤ score (3, i, j) - 1 ∨
        score (0, i, j + 1) ≤ score (3, i, j) - 1 ∨
        score (4, i, j) ≤ score (3, i, j) - 1 ∨
        score (5, i, j) ≤ score (3, i, j) - 1 := by
      simp only [score_le, offsets] at hb ⊢
      omega (config := {splitMinMax := false})
    rcases hd with hd | hd | hd | hd
    · exact descent_of_le (t := (0, i + 1, j)) (by simp [graph, support, Prod.ext_iff]) hd
    · exact descent_of_le (t := (0, i, j + 1)) (by simp [graph, support, Prod.ext_iff]) hd
    · exact descent_of_le (t := (4, i, j)) (by simp [graph, support, Prod.ext_iff]) hd
    · exact descent_of_le (t := (5, i, j)) (by simp [graph, support, Prod.ext_iff]) hd
  · have hb := (score_le 4 i j _).mp le_rfl
    have hd : score (0, i, j) ≤ score (4, i, j) - 1 ∨
        score (0, i + 1, j) ≤ score (4, i, j) - 1 ∨
        score (0, i, j + 1) ≤ score (4, i, j) - 1 := by
      simp only [score_le, offsets] at hb ⊢
      omega (config := {splitMinMax := false})
    rcases hd with hd | hd | hd
    · exact descent_of_le (t := (0, i, j)) (by simp [graph, support, Prod.ext_iff]) hd
    · exact descent_of_le (t := (0, i + 1, j)) (by simp [graph, support, Prod.ext_iff]) hd
    · exact descent_of_le (t := (0, i, j + 1)) (by simp [graph, support, Prod.ext_iff]) hd
  · have hb := (score_le 5 i j _).mp le_rfl
    have hd : score (0, i + 1, j) ≤ score (5, i, j) - 1 ∨
        score (0, i, j + 1) ≤ score (5, i, j) - 1 ∨
        score (0, i + 1, j + 1) ≤ score (5, i, j) - 1 := by
      simp only [score_le, offsets] at hb ⊢
      omega (config := {splitMinMax := false})
    rcases hd with hd | hd | hd
    · exact descent_of_le (t := (0, i + 1, j)) (by simp [graph, support, Prod.ext_iff]) hd
    · exact descent_of_le (t := (0, i, j + 1)) (by simp [graph, support, Prod.ext_iff]) hd
    · exact descent_of_le (t := (0, i + 1, j + 1)) (by simp [graph, support, Prod.ext_iff]) hd

private lemma geodesic (s : Simplex) : ∃ w : graph.Walk root s,
    w.length = (score s).toNat := by
  have h : ∀ n : ℕ, ∀ s : Simplex, (score s).toNat = n →
      ∃ w : graph.Walk root s, w.length = n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s hs
      have hnonneg := score_nonneg s
      by_cases hn : n = 0
      · have he := (score_zero s).mp (by omega)
        subst s
        exact ⟨.nil, hn.symm⟩
      · obtain ⟨t, ht, hd⟩ := score_descent s (by omega)
        have ht0 := score_nonneg t
        obtain ⟨w, hw⟩ := ih _ (by omega : (score t).toNat < n) t rfl
        exact ⟨w.append ht.symm.toWalk, by simp [hw]; omega⟩
  exact h _ s rfl

/-- The affine score gives the distance to every simplex in the inclusion graph. -/
theorem distance_formula (s : Simplex) : distance s = (score s).toNat := by
  obtain ⟨w, hw⟩ := geodesic s
  refine le_antisymm (hw ▸ graph.dist_le w) ?_
  have hl := potential_dist graph (fun s => (score s).toNat) (by
    intro s t h
    have hst := score_step s t h
    have hs := score_nonneg s
    have ht := score_nonneg t
    omega) w.reachable.symm
  simpa [score_root, SimpleGraph.dist_comm, distance] using hl

/-- Number of simplices at exact distance n. -/
def a (n : ℕ) : ℕ := Set.ncard {s : Simplex | distance s = n}

/-- Number of simplices at distance at most n. -/
def b (n : ℕ) : ℕ := Set.ncard {s : Simplex | distance s ≤ n}

private def slice (t : Fin 6) (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(n : ℤ) - 2) (n + 2)) ×ˢ (Finset.Icc (-(n : ℤ) - 2) (n + 2))).filter
    (fun p => score (t, p) ≤ n)

private lemma slice_mem (t : Fin 6) (n : ℕ) (p : ℤ × ℤ) :
    p ∈ slice t n ↔ score (t, p) ≤ n := by
  simp only [slice, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rcases p with ⟨i, j⟩
  fin_cases t <;> simp only [score_le, offsets] at h <;> dsimp <;> omega

private lemma slice_card_from_polygon (t : Fin 6) (n A B l r : ℕ) (i0 j0 : ℤ)
    (hlA : l ≤ A + 1) (hlB : l ≤ B + 1) (hrA : r ≤ A + 1) (hrB : r ≤ B + 1)
    (hdis : l + r ≤ A + B + 1)
    (hshape : ∀ i j : ℤ, score (t, i, j) ≤ n ↔
      i0 ≤ i ∧ i ≤ i0 + A ∧ j0 ≤ j ∧ j ≤ j0 + B ∧
      (l : ℤ) ≤ i + j - i0 - j0 ∧ i + j - i0 - j0 + r ≤ (A : ℤ) + B) :
    2 * ((slice t n).card : ℤ) =
      2 * (A + 1) * (B + 1) - (l : ℤ) * (l + 1) - (r : ℤ) * (r + 1) := by
  have he : slice t n = polygon A B l r i0 j0 := by
    ext ⟨i, j⟩
    rw [slice_mem, hshape, polygon_mem A B l r i0 j0 hlA hlB hrA hrB]
  rw [he]
  exact polygon_card A B l r i0 j0 hlA hlB hrA hrB hdis

private lemma slice_vertex (k : ℕ) (e : ℕ) (he : e ≤ 1) :
    ((slice 0 (2 * k + e)).card : ℤ) = 3 * k ^ 2 + 3 * k + 1 := by
  have h := slice_card_from_polygon 0 (2 * k + e)
    (2 * k) (2 * k) k k (-(k : ℤ)) (-(k : ℤ))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by
      intro i j
      simp only [score_le, offsets]
      push_cast
      omega)
  push_cast at h
  nlinarith only [h]

private lemma slice_edge_even (k : ℕ) :
    ((slice 1 (2 * (k + 1))).card : ℤ) = 3 * (k + 1) ^ 2 + (k + 1) := by
  have h := slice_card_from_polygon 1 (2 * (k + 1))
    (2 * k + 1) (2 * k + 2) (k + 1) (k + 1) (-(k : ℤ) - 1) (-(k : ℤ) - 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by
      intro i j
      simp only [score_le, offsets]
      push_cast
      omega)
  push_cast at h
  nlinarith only [h]

private lemma slice_edge_odd (k : ℕ) :
    ((slice 1 (2 * k + 1)).card : ℤ) = 3 * k ^ 2 + 5 * k + 2 := by
  have h := slice_card_from_polygon 1 (2 * k + 1)
    (2 * k + 1) (2 * k) k k (-(k : ℤ) - 1) (-(k : ℤ))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by
      intro i j
      simp only [score_le, offsets]
      push_cast
      omega)
  push_cast at h
  nlinarith only [h]

private lemma slice_face (k : ℕ) (e : ℕ) (he : e ≤ 1) :
    ((slice 4 (2 * k + 1 + e)).card : ℤ) = 3 * (k + 1) ^ 2 := by
  have h := slice_card_from_polygon 4 (2 * k + 1 + e)
    (2 * k + 1) (2 * k + 1) (k + 1) k (-(k : ℤ) - 1) (-(k : ℤ) - 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by
      intro i j
      simp only [score_le, offsets]
      push_cast
      omega)
  push_cast at h
  nlinarith only [h]

private lemma slice_vertical_card (n : ℕ) : (slice 2 n).card = (slice 1 n).card := by
  apply Finset.card_bij (fun p _ => (p.2, p.1))
  · rintro ⟨i, j⟩ h
    simp only [slice_mem, score_le, offsets] at h ⊢
    omega
  · rintro ⟨i, j⟩ _ ⟨u, v⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨i, j⟩ h
    refine ⟨(j, i), ?_, ?_⟩
    · simp only [slice_mem, score_le, offsets] at h ⊢
      omega
    · rfl

private lemma slice_diagonal_card (n : ℕ) : (slice 3 n).card = (slice 1 n).card := by
  apply Finset.card_bij (fun p _ => (p.1, -p.1 - p.2 - 1))
  · rintro ⟨i, j⟩ h
    simp only [slice_mem, score_le, offsets] at h ⊢
    omega
  · rintro ⟨i, j⟩ _ ⟨u, v⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨i, j⟩ h
    refine ⟨(i, -i - j - 1), ?_, ?_⟩
    · simp only [slice_mem, score_le, offsets] at h ⊢
      omega
    · apply Prod.ext
      · rfl
      · dsimp
        omega

private lemma slice_downward_card (n : ℕ) : (slice 5 n).card = (slice 4 n).card := by
  apply Finset.card_bij (fun p _ => (-p.1 - 1, -p.2 - 1))
  · rintro ⟨i, j⟩ h
    simp only [slice_mem, score_le, offsets] at h ⊢
    omega
  · rintro ⟨i, j⟩ _ ⟨u, v⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨i, j⟩ h
    refine ⟨(-i - 1, -j - 1), ?_, ?_⟩
    · simp only [slice_mem, score_le, offsets] at h ⊢
      omega
    · simp only [Prod.mk.injEq]
      omega

private def ball (n : ℕ) : Finset Simplex :=
  Finset.univ.biUnion (fun t => (slice t n).image (fun p => (t, p)))

private lemma ball_mem (n : ℕ) (s : Simplex) : s ∈ ball n ↔ distance s ≤ n := by
  rcases s with ⟨t, p⟩
  rw [distance_formula]
  have h : (score (t, p)).toNat ≤ n ↔ score (t, p) ≤ n := by omega
  rw [h]
  simp [ball, slice_mem]

private lemma shell_finite (n : ℕ) : {s : Simplex | distance s = n}.Finite := by
  apply (ball n).finite_toSet.subset
  intro s hs
  exact (ball_mem n s).mpr (le_of_eq hs)

private lemma b_eq_card (n : ℕ) : b n = (ball n).card := by
  have he : {s : Simplex | distance s ≤ n} = (ball n : Set Simplex) := by
    ext s
    simp [ball_mem]
  rw [b, he, Set.ncard_coe_finset]

private lemma ball_card_sum (n : ℕ) :
    (ball n).card = ∑ t : Fin 6, (slice t n).card := by
  have hd : (↑(Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint
      (fun t => (slice t n).image (fun p => (t, p))) := by
    rw [← Finset.pairwiseDisjoint_coe]
    apply (Set.pairwiseDisjoint_fiber (fun s : Simplex => s.1) _).mono
    intro t s hs
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hs
    rfl
  rw [ball, Finset.card_biUnion hd]
  apply Finset.sum_congr rfl
  intro t ht
  exact Finset.card_image_of_injective _ (Prod.mk_right_injective t)

private lemma ball_card_by_type (n : ℕ) :
    (ball n).card = (slice 0 n).card + 3 * (slice 1 n).card + 2 * (slice 4 n).card := by
  rw [ball_card_sum]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (slice 0 n).card + ((slice 1 n).card + ((slice 2 n).card +
    ((slice 3 n).card + ((slice 4 n).card + ((slice 5 n).card + 0))))) = _
  rw [slice_vertical_card, slice_diagonal_card, slice_downward_card]
  omega

private lemma ball_zero : ball 0 = {root} := by
  ext s
  rw [ball_mem]
  simp only [Finset.mem_singleton, distance_formula, Nat.le_zero]
  have hs := score_nonneg s
  rw [show (score s).toNat = 0 ↔ score s = 0 by omega, score_zero]

private lemma ball_even (k : ℕ) : ((ball (2 * k)).card : ℤ) = 18 * k ^ 2 + 6 * k + 1 := by
  cases k with
  | zero => simp [ball_zero]
  | succ k =>
    rw [ball_card_by_type]
    push_cast
    have hv := slice_vertex (k + 1) 0 (by omega)
    have hf := slice_face k 1 (by omega)
    simp only [Nat.add_zero] at hv
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at hf
    rw [hv, slice_edge_even k, hf]
    push_cast
    ring

private lemma ball_odd (k : ℕ) :
    ((ball (2 * k + 1)).card : ℤ) = 18 * k ^ 2 + 30 * k + 13 := by
  rw [ball_card_by_type]
  push_cast
  rw [slice_vertex k 1 (by omega), slice_edge_odd, slice_face k 0 (by omega)]
  ring

private lemma shell_succ (n : ℕ) : a (n + 1) + b n = b (n + 1) := by
  have he : (shell_finite (n + 1)).toFinset = ball (n + 1) \ ball n := by
    ext s
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_sdiff, ball_mem]
    omega
  rw [a, Set.ncard_eq_toFinset_card _ (shell_finite (n + 1)), he, b_eq_card, b_eq_card]
  apply Finset.card_sdiff_add_card_eq_card
  intro s hs
  exact (ball_mem (n + 1) s).mpr (((ball_mem n s).mp hs).trans (Nat.le_succ n))

private lemma shell_zero : a 0 = 1 := by
  have he : {s : Simplex | distance s = 0} = (ball 0 : Set Simplex) := by
    ext s
    simp [ball_mem]
  rw [a, he, Set.ncard_coe_finset, ball_zero, Finset.card_singleton]

private lemma shell_odd (k : ℕ) : (a (2 * k + 1) : ℤ) = 24 * k + 12 := by
  have h := congrArg (fun n : ℕ => (n : ℤ)) (shell_succ (2 * k))
  push_cast at h
  rw [b_eq_card, b_eq_card, ball_even, ball_odd] at h
  nlinarith

private lemma shell_even (k : ℕ) : (a (2 * (k + 1)) : ℤ) = 12 * (k + 1) := by
  have h := congrArg (fun n : ℕ => (n : ℤ)) (shell_succ (2 * k + 1))
  have hn : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
  push_cast at h
  rw [hn, b_eq_card, b_eq_card, ball_odd, ball_even] at h
  push_cast at h
  nlinarith

private lemma shell_formula_int (n : ℕ) : (a n : ℤ) =
    if n = 0 then 1 else if n % 2 = 0 then 6 * n else 12 * n := by
  by_cases hn : n = 0
  · subst n
    simp [shell_zero]
  · rw [ite_eq_right hn]
    by_cases he : n % 2 = 0
    · have hx : n = 2 * (n/2 - 1 + 1) := by omega
      rw [ite_eq_left he, hx, shell_even]
      push_cast
      ring
    · have hx : n = 2 * (n/2) + 1 := by omega
      rw [ite_eq_right he, hx, shell_odd]
      push_cast
      ring

/-- All vertex-root shell counts, including the singleton at radius zero. -/
theorem shell_formula (n : ℕ) :
    a n = if n = 0 then 1 else if n % 2 = 0 then 6 * n else 12 * n := by
  have h := shell_formula_int n
  split_ifs at h ⊢ <;> omega

/-- The shell and ball generating functions over the integers, with denominators cleared. -/
theorem result :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ 2) ^ 2 *
        (PowerSeries.mk fun n => (a n : ℤ)) =
      1 + 12 * PowerSeries.X + 10 * PowerSeries.X ^ 2 +
        12 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4 ∧
    (1 - (PowerSeries.X : PowerSeries ℤ)) * (PowerSeries.mk fun n => (b n : ℤ)) =
        (PowerSeries.mk fun n => (a n : ℤ)) := by
  constructor
  · let S : PowerSeries ℤ := PowerSeries.mk fun n => (a n : ℤ)
    change (1 - PowerSeries.X ^ 2) ^ 2 * S = _
    have he : (1 - PowerSeries.X ^ 2) ^ 2 * S =
        S - 2 * (PowerSeries.X ^ 2 * S) + PowerSeries.X ^ 4 * S := by ring
    rw [he]
    ext n
    simp only [map_add, map_sub, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_X_pow, PowerSeries.coeff_X, PowerSeries.coeff_one,
      PowerSeries.coeff_mk, S, shell_formula_int]
    by_cases hn : n < 5
    · interval_cases n <;> norm_num
    · have hm2 : (n - 2) % 2 = n % 2 := by omega
      have hm4 : (n - 4) % 2 = n % 2 := by omega
      simp only [ite_eq_left (show 2 ≤ n by omega), ite_eq_left (show 4 ≤ n by omega),
        ite_eq_right (show n ≠ 0 by omega), ite_eq_right (show n - 2 ≠ 0 by omega),
        ite_eq_right (show n - 4 ≠ 0 by omega), hm2, hm4,
        ite_eq_right (show n ≠ 1 by omega), ite_eq_right (show n ≠ 2 by omega),
        ite_eq_right (show n ≠ 3 by omega), ite_eq_right (show n ≠ 4 by omega)]
      split_ifs <;> omega
  · let B : PowerSeries ℤ := PowerSeries.mk fun n => (b n : ℤ)
    change (1 - PowerSeries.X) * B = _
    have he : (1 - PowerSeries.X) * B = B - PowerSeries.X ^ 1 * B := by ring
    rw [he]
    ext n
    simp only [map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk, B]
    cases n with
    | zero => simp [b_eq_card, ball_zero, shell_zero]
    | succ n =>
      have h := congrArg (fun m : ℕ => (m : ℤ)) (shell_succ n)
      push_cast at h
      simp only [ite_eq_left (show 1 ≤ n.succ by omega), Nat.succ_sub_one]
      omega

end D5.S3.StatisticalMechanics.KisrhombilleVertexCoordination
