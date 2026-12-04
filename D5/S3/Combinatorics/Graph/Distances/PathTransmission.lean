/- GID: D5/S3/Combinatorics/Graph/Distances/PathTransmission
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/PathTransmission
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Paths maximize the difference between the two transmission tails. -/

import D5.S3.Combinatorics.Graph.Distances.RootedTransmission
import D5.S3.Combinatorics.Graph.Distances.GraphDistance
import Mathlib.Order.Interval.Finset.Fin

/-! # Paths maximize the difference between the two transmission tails. -/

open scoped BigOperators
open Finset SimpleGraph

namespace D5.S3.Combinatorics.Graph.Distances.Transmission

private theorem pathSide (n : ℕ) (hT : (pathGraph n).IsTree)
    (u v : Fin n) (h : u.val + 1 = v.val) :
    childSide hT u v = Ioi u := by
  have ha : (pathGraph n).Adj u v := pathGraph_adj.mpr (Or.inl h)
  ext x
  rw [mem_childSide, mem_Ioi]
  change _ ↔ u.val < x.val
  constructor
  · intro hx
    have hd := edge_distance_of_mem hT ha hx
    rw [OmegaMath.Combinatorics.Graph.GraphDistance.pathGraph_dist,
      OmegaMath.Combinatorics.Graph.GraphDistance.pathGraph_dist] at hd
    unfold Nat.dist at hd
    omega
  · intro hx
    by_contra hmem
    have hd := edge_distance_of_notMem hT ha hmem
    rw [OmegaMath.Combinatorics.Graph.GraphDistance.pathGraph_dist,
      OmegaMath.Combinatorics.Graph.GraphDistance.pathGraph_dist] at hd
    unfold Nat.dist at hd
    omega

private theorem pathTransmission_step (n : ℕ) (hT : (pathGraph n).IsTree)
    (u v : Fin n) (h : u.val + 1 = v.val) :
    (transmission (pathGraph n) v : ℚ) + g n v.val =
      (transmission (pathGraph n) u : ℚ) + g n u.val := by
  have he := congrArg (fun z : ℤ => (z : ℚ))
    (transmission_edge hT (pathGraph_adj.mpr (Or.inl h)))
  rw [pathSide n hT u v h, Fin.card_Ioi, Fintype.card_fin] at he
  have hn : 1 + u.val ≤ n := by have := u.isLt; omega
  have hcast : ((↑(n - 1 - u.val : ℕ) : ℚ)) = (n : ℚ) - 1 - u.val := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hv : (v.val : ℚ) = u.val + 1 := by exact_mod_cast h.symm
  push_cast at he
  rw [hcast] at he
  unfold g
  rw [hv]
  nlinarith

private theorem pathTransmission_const (n : ℕ) (hT : (pathGraph n).IsTree) (zero : Fin n)
    (hz : zero.val = 0) (j : ℕ) (hj : j < n) :
    (transmission (pathGraph n) ⟨j, hj⟩ : ℚ) + g n j =
      (transmission (pathGraph n) zero : ℚ) + g n 0 := by
  induction j with
  | zero =>
    have he : (⟨0, hj⟩ : Fin n) = zero := Fin.ext hz.symm
    simp [he]
  | succ j ih =>
    have hj' : j < n := by omega
    exact (pathTransmission_step n hT ⟨j, hj'⟩ ⟨j + 1, hj⟩ rfl).trans (ih hj')

private theorem pathHeight_formula (n : ℕ) (c v : Fin n) :
    centeredHeight (pathGraph n) c v = g n c.val - g n v.val := by
  have hn : 0 < n := Nat.zero_lt_of_lt c.isLt
  have hT : (pathGraph n).IsTree := isTree_pathGraph.mpr hn.ne'
  have hc := pathTransmission_const n hT ⟨0, hn⟩ rfl c.val c.isLt
  have hv := pathTransmission_const n hT ⟨0, hn⟩ rfl v.val v.isLt
  unfold centeredHeight
  linarith

private def pathRankVertex (n : ℕ) (j : Fin n) : Fin n :=
  ⟨if j.val % 2 = 0 then j.val / 2 else n - 1 - j.val / 2, by
    have := j.isLt
    split <;> omega⟩

private noncomputable def pathRankEquiv (n : ℕ) : Fin n ≃ Fin n :=
  Equiv.ofBijective (pathRankVertex n) <| Finite.injective_iff_bijective.mp <| by
    intro a b h
    apply Fin.ext
    have ha := a.isLt
    have hb := b.isLt
    have hv := congrArg Fin.val h
    simp only [pathRankVertex] at hv
    split at hv <;> split at hv <;> omega

private theorem pathHeight_rank (m ep : ℕ) (j : Fin (2 * m + ep)) (hep : ep ≤ 1)
    (c : Fin (2 * m + ep)) (hc : c.val = m) :
    centeredHeight (pathGraph (2 * m + ep)) c (pathRankEquiv (2 * m + ep) j) =
      q ep (↑(m - j.val / 2 : ℕ)) := by
  rw [pathHeight_formula, hc]
  have hj : j.val / 2 ≤ m := by have := j.isLt; omega
  have hs : (j.val / 2 : ℕ) + 1 ≤ 2 * m + ep := by have := j.isLt; omega
  have he : (g (↑(2 * m + ep : ℕ)) ((pathRankVertex (2 * m + ep) j).val : ℚ)) =
      g (↑(2 * m + ep : ℕ)) (↑(j.val / 2 : ℕ)) := by
    simp only [pathRankVertex]
    split
    · rfl
    · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      unfold g
      ring
  change g (↑(2 * m + ep : ℕ)) m -
    g (↑(2 * m + ep : ℕ)) ((pathRankVertex (2 * m + ep) j).val : ℚ) = _
  rw [he]
  push_cast
  exact tip_feasibility (ep : ℚ) m (j.val / 2) hj

private theorem lowerThreshold (r : ℕ) (ep kap : ℚ)
    (he0 : 0 ≤ ep) (he1 : ep ≤ 1) (hk0 : 0 ≤ kap) (hk1 : kap ≤ 1) :
    q ep r ≤ (r : ℚ) * (r + kap) ∧ (r : ℚ) * (r + kap) ≤ q ep (↑(r + 1 : ℕ)) := by
  have hr : 0 ≤ (r : ℚ) := Nat.cast_nonneg r
  have h₁ := mul_nonneg hr (show 0 ≤ 1 + kap - ep by linarith)
  have h₂ := mul_nonneg hr (show 0 ≤ 1 + ep - kap by linarith)
  unfold q
  push_cast
  constructor <;> linarith

private theorem upperThreshold (M : ℕ) (ep kap : ℚ)
    (he0 : 0 ≤ ep) (hk0 : 0 ≤ kap) (hk1 : kap ≤ 1) :
    q ep M ≤ (M : ℚ) * (M + ep - kap) ∧
      (M : ℚ) * (M + ep - kap) ≤ q ep (↑(M + 1 : ℕ)) := by
  have hM : 0 ≤ (M : ℚ) := Nat.cast_nonneg M
  have h₁ := mul_nonneg hM (show 0 ≤ 1 - kap by linarith)
  have h₂ := mul_nonneg hM (show 0 ≤ 1 + kap by linarith)
  unfold q
  push_cast
  constructor <;> linarith

private theorem fullArm_zero (r M : ℕ) (ep kap : ℚ)
    (he0 : 0 ≤ ep) (he1 : ep ≤ 1) (hk0 : 0 ≤ kap) (hk1 : kap ≤ 1) :
    (∑ j ∈ range (r + M),
      capCharge (r * (r + kap)) (M * (M + ep - kap)) (q ep (↑(j + 1 : ℕ)))) = 0 := by
  let qj (j : ℕ) := q ep (↑(j + 1 : ℕ))
  let α : ℚ := r * (r + kap)
  let β : ℚ := M * (M + ep - kap)
  have hl := lowerThreshold r ep kap he0 he1 hk0 hk1
  have hu := upperThreshold M ep kap he0 hk0 hk1
  have hsplit (j : ℕ) (hj : j ∈ range M) : min (qj (r + j)) α = α := by
    have h := q_monotone ep he0 (show r + 1 ≤ r + j + 1 by omega)
    exact min_eq_right (hl.2.trans h)
  have hlow (j : ℕ) (hj : j ∈ range r) : min (qj j) α = qj j := by
    have h := q_monotone ep he0 (show j + 1 ≤ r from mem_range.mp hj)
    exact min_eq_left (h.trans hl.1)
  have hlowSum : (∑ j ∈ range (r + M), min (qj j) α) =
      prefixSquare ep r + M * α := by
    rw [sum_range_add]
    rw [sum_congr rfl hlow, sum_congr rfl hsplit]
    simp [qj, Nat.cast_add, sum_q, nsmul_eq_mul]
  have hupper (j : ℕ) (hj : j ∈ range M) : max 0 (qj j - β) = 0 := by
    have h := q_monotone ep he0 (show j + 1 ≤ M from mem_range.mp hj)
    exact max_eq_left (sub_nonpos.mpr (h.trans hu.1))
  have hhigh (j : ℕ) (hj : j ∈ range r) : max 0 (qj (M + j) - β) = qj (M + j) - β := by
    have h := q_monotone ep he0 (show M + 1 ≤ M + j + 1 by omega)
    exact max_eq_right (sub_nonneg.mpr (hu.2.trans h))
  have hhighSum : (∑ j ∈ range (r + M), max 0 (qj j - β)) =
      prefixSquare ep (↑(r + M : ℕ)) - prefixSquare ep M - r * β := by
    have hqsum : (∑ j ∈ range (r + M), qj j) = prefixSquare ep (↑(r + M : ℕ)) := by
      simpa only [qj, Nat.cast_add, Nat.cast_one] using sum_q ep (r + M)
    rw [Nat.add_comm r M, sum_range_add] at hqsum ⊢
    rw [sum_congr rfl hupper, sum_congr rfl hhigh, sum_sub_distrib]
    have hqM : (∑ j ∈ range M, qj j) = prefixSquare ep M := by
      simpa only [qj, Nat.cast_add, Nat.cast_one] using sum_q ep M
    rw [hqM] at hqsum
    simp only [sum_const_zero, zero_add, sum_const, card_range, nsmul_eq_mul]
    push_cast at hqsum ⊢
    linarith
  change (∑ j ∈ range (r + M), (min (qj j) α - max 0 (qj j - β))) = 0
  rw [sum_sub_distrib, hlowSum, hhighSum]
  dsimp [α, β]
  push_cast
  unfold prefixSquare
  ring

private theorem pairSum (F : ℕ → ℚ) (m : ℕ) :
    (∑ j ∈ range (2 * m), F (j / 2)) = 2 * ∑ j ∈ range m, F j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, sum_range_succ, sum_range_succ,
      show (2 * m + 1) / 2 = m by omega, show (2 * m) / 2 = m by omega, ih,
      sum_range_succ]
    ring

private theorem pathRankCharge_zero (r M ep kap : ℕ) (he : ep ≤ 1) (hk : kap ≤ 1) :
    (∑ j : Fin (2 * (r + M) + ep),
      capCharge (r * (r + (kap : ℚ))) (M * (M + (ep : ℚ) - kap))
        (q ep (↑(r + M - j.val / 2 : ℕ)))) = 0 := by
  let m := r + M
  let α : ℚ := r * (r + (kap : ℚ))
  let β : ℚ := M * (M + (ep : ℚ) - kap)
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hβ : 0 ≤ β := by
    rcases (show kap = 0 ∨ kap = 1 by omega) with rfl | rfl
    · simp only [β, Nat.cast_zero, sub_zero]
      positivity
    · by_cases hM : M = 0
      · simp [β, hM]
      have hM' : (1 : ℚ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
      dsimp [β]
      exact mul_nonneg (Nat.cast_nonneg M) (by linarith [Nat.cast_nonneg (α := ℚ) ep])
  let F (j : ℕ) := capCharge α β (q ep (↑(m - j : ℕ)))
  have hm : F m = 0 := by simp [F, q, capCharge, min_eq_left hα, max_eq_left (neg_nonpos.mpr hβ)]
  have harm : (∑ j ∈ range m, F j) = 0 := by
    rw [← sum_range_reflect F m]
    calc
      _ = ∑ j ∈ range m, capCharge α β (q ep (↑(j + 1 : ℕ))) := by
        apply sum_congr rfl
        intro j hj
        have hj' := mem_range.mp hj
        have heq : m - (m - 1 - j) = j + 1 := by omega
        simp [F, heq]
      _ = _ := fullArm_zero r M ep kap (Nat.cast_nonneg _) (by exact_mod_cast he)
        (Nat.cast_nonneg _) (by exact_mod_cast hk)
  change (∑ j : Fin (2 * m + ep), F (j.val / 2)) = 0
  rw [Fin.sum_univ_eq_sum_range (fun j => F (j / 2))]
  rcases (show ep = 0 ∨ ep = 1 by omega) with h | h
  · rw [h, add_zero, pairSum, harm, mul_zero]
  · rw [h, sum_range_succ, pairSum, harm, show (2 * m) / 2 = m by omega, hm]
    ring

private theorem rankCutoffs (r M ep kap j : ℕ) (he : ep ≤ 1) (hk : kap ≤ 1) :
    let n := 2 * (r + M) + ep
    let k := 2 * r + kap
    let α : ℚ := r * (r + (kap : ℚ))
    let β : ℚ := M * (M + (ep : ℚ) - kap)
    let x := q ep (↑(r + M - j / 2 : ℕ))
    (j < k → β ≤ x) ∧ (k ≤ j → x ≤ β) ∧
      (j < n - k → α ≤ x) ∧ (n - k ≤ j → x ≤ α) := by
  dsimp only
  have he0 := Nat.cast_nonneg (α := ℚ) ep
  have he1 : (ep : ℚ) ≤ 1 := by exact_mod_cast he
  have hk0 := Nat.cast_nonneg (α := ℚ) kap
  have hk1 : (kap : ℚ) ≤ 1 := by exact_mod_cast hk
  have hl := lowerThreshold r ep kap he0 he1 hk0 hk1
  have hu := upperThreshold M ep kap he0 hk0 hk1
  have hq := q_monotone (ep : ℚ) he0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hj
    rcases (show kap = 0 ∨ kap = 1 by omega) with rfl | rfl
    · exact hu.2.trans (hq (show M + 1 ≤ r + M - j / 2 by omega))
    · have ht : (M : ℚ) * (M + (ep : ℚ) - (↑(1 : ℕ) : ℚ)) = q ep M := by
        simp [q]
      rw [ht]
      exact hq (show M ≤ r + M - j / 2 by omega)
  · intro hj
    exact (hq (show r + M - j / 2 ≤ M by omega)).trans hu.1
  · intro hj
    rcases (show ep = 0 ∨ ep = 1 by omega) with rfl | rfl
    · exact hl.2.trans (hq (show r + 1 ≤ r + M - j / 2 by omega))
    rcases (show kap = 0 ∨ kap = 1 by omega) with rfl | rfl
    · have ht : (r : ℚ) * (r + (↑(0 : ℕ) : ℚ)) = q 1 r := by simp [q]
      rw [ht]
      exact hq (show r ≤ r + M - j / 2 by omega)
    · exact hl.2.trans (hq (show r + 1 ≤ r + M - j / 2 by omega))
  · intro hj
    rcases (show kap = 0 ∨ kap = 1 by omega) with rfl | rfl
    · exact (hq (show r + M - j / 2 ≤ r by omega)).trans hl.1
    rcases (show ep = 0 ∨ ep = 1 by omega) with rfl | rfl
    · have ht : (r : ℚ) * (r + (↑(1 : ℕ) : ℚ)) = q 0 (↑(r + 1 : ℕ)) := by
        push_cast
        unfold q
        ring
      rw [ht]
      exact hq (show r + M - j / 2 ≤ r + 1 by omega)
    · exact (hq (show r + M - j / 2 ≤ r by omega)).trans hl.1

private def score {V : Type*} (f : V → ℚ) (hi lo : Finset V) : ℚ :=
  (∑ v ∈ hi, f v) - ∑ v ∈ lo, f v

private noncomputable def scores {V : Type*} [Fintype V] (f : V → ℚ) (k : ℕ) : Finset ℚ :=
  open Classical in
  let choices := (univ : Finset V).powersetCard k
  insert 0 ((choices ×ˢ choices).image (fun p => score f p.1 p.2))

/-- The sum of the largest k transmissions minus the sum of the smallest k,
viewed as the maximum over two k-element selections of vertices. -/
noncomputable def transmissionSpread {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℚ :=
  (scores (fun v => (transmission G v : ℚ)) k).max' (by
    classical
    simp [scores])

private theorem score_le_spread {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hi lo : Finset V) (k : ℕ) (hh : hi.card = k) (hl : lo.card = k) :
    score (fun v => (transmission G v : ℚ)) hi lo ≤ transmissionSpread G k := by
  classical
  apply le_max'
  apply mem_insert_of_mem
  apply mem_image.mpr
  exact ⟨(hi, lo), mem_product.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _, hh⟩, mem_powersetCard.mpr ⟨subset_univ _, hl⟩⟩, rfl⟩

private theorem spread_le {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) (z : ℚ)
    (hz : 0 ≤ z)
    (h : ∀ hi lo : Finset V, hi.card = k → lo.card = k →
      score (fun v => (transmission G v : ℚ)) hi lo ≤ z) :
    transmissionSpread G k ≤ z := by
  classical
  apply max'_le
  intro y hy
  rcases mem_insert.mp hy with rfl | hy
  · exact hz
  obtain ⟨⟨hi, lo⟩, hp, rfl⟩ := mem_image.mp hy
  obtain ⟨hh, hl⟩ := mem_product.mp hp
  exact h hi lo (mem_powersetCard.mp hh).2 (mem_powersetCard.mp hl).2

private theorem centeredScore {V : Type*} [Fintype V] (G : SimpleGraph V) (c : V)
    (hi lo : Finset V) (h : hi.card = lo.card) :
    score (centeredHeight G c) hi lo = score (fun v => (transmission G v : ℚ)) hi lo := by
  simp only [score, centeredHeight, sum_sub_distrib, sum_const, nsmul_eq_mul, h]
  ring

private theorem exactThreshold {V : Type*} [Fintype V] (f : V → ℚ) (α β : ℚ)
    (hi lo : Finset V) (k : ℕ) (hh : hi.card = k) (hl : lo.card = k)
    (hhi : ∀ v, (v ∈ hi → β ≤ f v) ∧ (v ∉ hi → f v ≤ β))
    (hlo : ∀ v, (v ∈ lo → f v ≤ α) ∧ (v ∉ lo → α ≤ f v)) :
    score f hi lo = k * β + ((Fintype.card V : ℚ) - k) * α -
      ∑ v : V, capCharge α β (f v) := by
  classical
  have htop : (∑ v ∈ hi, f v) = k * β + ∑ v : V, max 0 (f v - β) := by
    rw [← sum_subset (subset_univ hi) (fun v _ hv => max_eq_left (sub_nonpos.mpr ((hhi v).2 hv)))]
    rw [sum_congr rfl (fun v hv => max_eq_right (sub_nonneg.mpr ((hhi v).1 hv))),
      sum_sub_distrib, sum_const, hh, nsmul_eq_mul]
    ring
  have hbottom : (∑ v ∈ lo, f v) = k * α - ∑ v : V, max 0 (α - f v) := by
    rw [← sum_subset (subset_univ lo) (fun v _ hv => max_eq_left (sub_nonpos.mpr ((hlo v).2 hv)))]
    rw [sum_congr rfl (fun v hv => max_eq_right (sub_nonneg.mpr ((hlo v).1 hv))),
      sum_sub_distrib, sum_const, hl, nsmul_eq_mul]
    ring
  have hpoint (v : V) : min (f v) α = α - max 0 (α - f v) := by
    rcases le_total (f v) α with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr h)]
      ring
    · rw [min_eq_right h, max_eq_left (sub_nonpos.mpr h), sub_zero]
  simp only [score, capCharge, htop, hbottom, hpoint, sum_sub_distrib, sum_const,
    card_univ, nsmul_eq_mul]
  ring

private theorem path_spread_ge (r M ep kap : ℕ) (he : ep ≤ 1) (hk : kap ≤ 1)
    (hnk : 2 * r + kap ≤ (2 * (r + M) + ep) / 2) (hkpos : 0 < 2 * r + kap) :
    (2 * r + (kap : ℚ)) * (M * (M + (ep : ℚ) - kap)) +
        ((↑(2 * (r + M) + ep : ℕ) : ℚ) - (2 * r + kap)) * (r * (r + (kap : ℚ))) ≤
      transmissionSpread (pathGraph (2 * (r + M) + ep)) (2 * r + kap) := by
  classical
  let m := r + M
  let n := 2 * m + ep
  let k := 2 * r + kap
  let α : ℚ := r * (r + (kap : ℚ))
  let β : ℚ := M * (M + (ep : ℚ) - kap)
  have hm : m < n := by dsimp [m, n]; omega
  have hk' : k < n := by dsimp [k, n, m]; omega
  have hnk' : n - k < n := by dsimp [k, n, m]; omega
  let c : Fin n := ⟨m, hm⟩
  let f (j : Fin n) := q ep (↑(m - j.val / 2 : ℕ))
  let hi : Finset (Fin n) := Iio ⟨k, hk'⟩
  let lo : Finset (Fin n) := Ici ⟨n - k, hnk'⟩
  have hhi : hi.card = k := Fin.card_Iio _
  have hlo : lo.card = k := (Fin.card_Ici _).trans (by
    change n - (n - k) = k
    omega)
  have hs := exactThreshold f α β hi lo k hhi hlo
    (fun v => by
      have h := rankCutoffs r M ep kap v.val he hk
      have hm : v ∈ hi ↔ v.val < k := mem_Iio
      exact ⟨fun hv => h.1 (hm.mp hv), fun hv => h.2.1 (le_of_not_gt fun hh => hv (hm.mpr hh))⟩)
    (fun v => by
      have h := rankCutoffs r M ep kap v.val he hk
      have hm : v ∈ lo ↔ n - k ≤ v.val := mem_Ici
      exact ⟨fun hv => h.2.2.2 (hm.mp hv),
        fun hv => h.2.2.1 (lt_of_not_ge fun hh => hv (hm.mpr hh))⟩)
  have hzero := pathRankCharge_zero r M ep kap he hk
  change (∑ j : Fin n, capCharge α β (f j)) = 0 at hzero
  rw [hzero, sub_zero, Fintype.card_fin] at hs
  let e := pathRankEquiv n
  have heq (v : Fin n) : centeredHeight (pathGraph n) c (e v) = f v :=
    pathHeight_rank m ep v he c rfl
  have hscore :
      score (centeredHeight (pathGraph n) c) (hi.map e.toEmbedding) (lo.map e.toEmbedding) =
        score f hi lo := by
    simp only [score, sum_map, Equiv.coe_toEmbedding, heq]
  have hmaphi : (hi.map e.toEmbedding).card = k := by simpa using hhi
  have hmaplo : (lo.map e.toEmbedding).card = k := by simpa using hlo
  rw [centeredScore _ _ _ _ (hmaphi.trans hmaplo.symm)] at hscore
  have hout := score_le_spread (pathGraph n) _ _ k hmaphi hmaplo
  rw [hscore, hs] at hout
  dsimp only [n, m, k, α, β] at hout
  push_cast at hout ⊢
  exact hout

private def halfProduct (a : ℕ) : ℕ := (a / 2) * ((a + 1) / 2)

private theorem halfProduct_monotone : Monotone halfProduct := by
  intro a b hab
  unfold halfProduct
  exact Nat.mul_le_mul (by omega) (by omega)

private theorem threshold_parameters (r M ep kap : ℕ) (he : ep ≤ 1) (hk : kap ≤ 1)
    (h : 2 * r + kap ≤ (2 * (r + M) + ep) / 2) :
    (r : ℚ) * (r + (kap : ℚ)) ≤ (M : ℚ) * (M + (ep : ℚ) - kap) := by
  let n := 2 * (r + M) + ep
  let k := 2 * r + kap
  have hmono : halfProduct k ≤ halfProduct (n - k) :=
    halfProduct_monotone (by dsimp [n, k]; omega)
  have hα : (halfProduct k : ℚ) = (r : ℚ) * (r + (kap : ℚ)) := by
    have h₁ : k / 2 = r := by dsimp [k]; omega
    have h₂ : (k + 1) / 2 = r + kap := by dsimp [k]; omega
    simp [halfProduct, h₁, h₂]
  have hβ : (halfProduct (n - k) : ℚ) = (M : ℚ) * (M + (ep : ℚ) - kap) := by
    by_cases hp : kap ≤ ep
    · have h₁ : (n - k) / 2 = M := by dsimp [n, k]; omega
      have h₂ : (n - k + 1) / 2 = M + ep - kap := by dsimp [n, k]; omega
      simp [halfProduct, h₁, h₂, Nat.cast_sub (show kap ≤ M + ep by omega)]
    · have h₁ : ep = 0 := by omega
      have h₂ : kap = 1 := by omega
      have hM : 1 ≤ M := by omega
      have h₃ : (n - k) / 2 = M - 1 := by dsimp [n, k]; omega
      have h₄ : (n - k + 1) / 2 = M := by dsimp [n, k]; omega
      simp [halfProduct, h₁, h₂, h₃, h₄, Nat.cast_sub hM, mul_comm]
  rw [← hα, ← hβ]
  exact_mod_cast hmono

/-- Tamura, Palacios and Petojević, Conjecture 7.2, for all finite trees
and each admissible index. -/
theorem tamura_path_maximum {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ Fintype.card V / 2) :
    transmissionSpread G k ≤ transmissionSpread (pathGraph (Fintype.card V)) k := by
  classical
  let n := Fintype.card V
  let m := n / 2
  let ep := n % 2
  let r := k / 2
  let kap := k % 2
  let M := m - r
  have hn : n = 2 * (r + M) + ep := by dsimp [m, M, ep, r]; omega
  have hke : k = 2 * r + kap := by dsimp [r, kap]; omega
  have he : ep ≤ 1 := by dsimp [ep]; omega
  have hkap : kap ≤ 1 := by dsimp [kap]; omega
  have hindex : 2 * r + kap ≤ (2 * (r + M) + ep) / 2 := by
    rw [← hn, ← hke]
    exact hk'
  let α : ℚ := r * (r + (kap : ℚ))
  let β : ℚ := M * (M + (ep : ℚ) - kap)
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hab : α ≤ β := threshold_parameters r M ep kap he hkap hindex
  obtain ⟨c, hc⟩ := treeCharge_nonneg hG r M (ep : ℚ) (kap : ℚ)
    (Nat.cast_nonneg _) (by exact_mod_cast he) (Nat.cast_nonneg _) (by exact_mod_cast hkap)
    (by exact_mod_cast hn) hα hab
  have htree : transmissionSpread G k ≤ k * β + ((n : ℚ) - k) * α := by
    apply spread_le
    · exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hα.trans hab))
        (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (show k ≤ n by dsimp [n]; omega))) hα)
    · intro hi lo hhi hlo
      rw [← centeredScore G c hi lo (hhi.trans hlo.symm)]
      have hbound := spread_threshold (centeredHeight G c) hi lo k hhi hlo α β
      change 0 ≤ ∑ x : V, capCharge α β (centeredHeight G c x) at hc
      exact hbound.trans (sub_le_self _ hc)
  refine htree.trans ?_
  have hpath := path_spread_ge r M ep kap he hkap hindex (by omega)
  change (k : ℚ) * β + ((n : ℚ) - k) * α ≤ transmissionSpread (pathGraph n) k
  rw [hn, hke]
  push_cast at hpath ⊢
  exact hpath

/-- Any nonincreasing ordering of the vertex transmissions computes the same
spread by summing the first and last k entries. -/
theorem transmissionSpread_eq_sortedTails {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : 0 < k) (hkn : k < Fintype.card V)
    (e : Fin (Fintype.card V) ≃ V)
    (hmono : Antitone fun j => (transmission G (e j) : ℚ)) :
    transmissionSpread G k =
      (∑ j ∈ Iio (⟨k, hkn⟩ : Fin (Fintype.card V)), (transmission G (e j) : ℚ)) -
        ∑ j ∈ Ici (⟨Fintype.card V - k, by omega⟩ : Fin (Fintype.card V)),
          (transmission G (e j) : ℚ) := by
  classical
  let F (v : V) := (transmission G v : ℚ)
  let b : Fin (Fintype.card V) := ⟨k, hkn⟩
  let a : Fin (Fintype.card V) := ⟨Fintype.card V - k, by omega⟩
  let hi := (Iio b).map e.toEmbedding
  let lo := (Ici a).map e.toEmbedding
  have hhi : hi.card = k := by
    rw [card_map, Fin.card_Iio]
  have hlo : lo.card = k := by
    rw [card_map, Fin.card_Ici]
    change Fintype.card V - (Fintype.card V - k) = k
    omega
  have himem (v : V) : v ∈ hi ↔ e.symm v < b := mem_map_equiv.trans mem_Iio
  have lomem (v : V) : v ∈ lo ↔ a ≤ e.symm v := mem_map_equiv.trans mem_Ici
  have hcut := exactThreshold F (F (e a)) (F (e b)) hi lo k hhi hlo
    (fun v => by
      refine ⟨fun hv => ?_, fun hv => ?_⟩
      · simpa only [Equiv.apply_symm_apply] using hmono ((himem v).mp hv).le
      · have hvb : b ≤ e.symm v := le_of_not_gt (mt (himem v).mpr hv)
        simpa only [Equiv.apply_symm_apply] using hmono hvb)
    (fun v => by
      refine ⟨fun hv => ?_, fun hv => ?_⟩
      · simpa only [Equiv.apply_symm_apply] using hmono ((lomem v).mp hv)
      · have hva : e.symm v < a := lt_of_not_ge (mt (lomem v).mpr hv)
        simpa only [Equiv.apply_symm_apply] using hmono hva.le)
  have hb (S T : Finset V) (hs : S.card = k) (ht : T.card = k) :
      score F S T ≤ score F hi lo :=
    (spread_threshold F S T k hs ht (F (e a)) (F (e b))).trans_eq hcut.symm
  have hz : 0 ≤ score F hi lo := by
    simpa only [score, sub_self] using hb hi hi hhi hhi
  have h := le_antisymm (spread_le G k _ hz hb) (score_le_spread G hi lo k hhi hlo)
  simpa only [score, hi, lo, sum_map, Equiv.coe_toEmbedding, F] using h

end D5.S3.Combinatorics.Graph.Distances.Transmission
